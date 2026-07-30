"use strict";

(() => {
  const canvas = document.getElementById("worldCanvas");
  const wrap = document.getElementById("canvasWrap");
  const ctx = canvas.getContext("2d", { alpha: false });
  const historyCanvas = document.getElementById("historyCanvas");
  const historyCtx = historyCanvas.getContext("2d");

  const ui = {
    playBtn: document.getElementById("playBtn"),
    stepBtn: document.getElementById("stepBtn"),
    resetBtn: document.getElementById("resetBtn"),
    clearBtn: document.getElementById("clearBtn"),
    saveBtn: document.getElementById("saveBtn"),
    loadBtn: document.getElementById("loadBtn"),
    randomDnaBtn: document.getElementById("randomDnaBtn"),
    runStatus: document.getElementById("runStatus"),
    fpsLabel: document.getElementById("fpsLabel"),
    stepStat: document.getElementById("stepStat"),
    populationStat: document.getElementById("populationStat"),
    speciesStat: document.getElementById("speciesStat"),
    energyStat: document.getElementById("energyStat"),
    birthStat: document.getElementById("birthStat"),
    deathStat: document.getElementById("deathStat"),
    speedRange: document.getElementById("speedRange"),
    speedValue: document.getElementById("speedValue"),
    initialRange: document.getElementById("initialRange"),
    initialValue: document.getElementById("initialValue"),
    mutationRange: document.getElementById("mutationRange"),
    mutationValue: document.getElementById("mutationValue"),
    nutrientRange: document.getElementById("nutrientRange"),
    nutrientValue: document.getElementById("nutrientValue"),
    worldSizeSelect: document.getElementById("worldSizeSelect"),
    wrapCheck: document.getElementById("wrapCheck"),
    inspectHint: document.getElementById("inspectHint"),
    inspector: document.getElementById("inspector"),
    speciesSwatch: document.getElementById("speciesSwatch"),
    speciesName: document.getElementById("speciesName"),
    dnaCode: document.getElementById("dnaCode"),
    ageValue: document.getElementById("ageValue"),
    inspectEnergy: document.getElementById("inspectEnergy"),
    generationValue: document.getElementById("generationValue"),
    ruleTable: document.getElementById("ruleTable"),
  };

  const ACTION_NAMES = ["移動", "採食", "光合成", "繁殖", "追跡", "回避", "休息", "突進"];
  const TURN_NAMES = ["直進", "右折", "左折", "反転"];
  const DIRS = [
    [0, -1], [1, -1], [1, 0], [1, 1],
    [0, 1], [-1, 1], [-1, 0], [-1, -1],
  ];
  const SAVE_KEY = "dna-cell-automaton-save-v1";
  const MAX_CREATURES = 8500;
  const DNA_LENGTH = 8;

  let worldWidth = 180;
  let worldHeight = 120;
  let nutrient = new Float32Array(worldWidth * worldHeight);
  let trail = new Uint8Array(worldWidth * worldHeight);
  let occupied = new Int32Array(worldWidth * worldHeight);
  let creatures = [];
  let running = false;
  let stepCount = 0;
  let births = 0;
  let deaths = 0;
  let nextId = 1;
  let history = [];
  let selectedId = null;
  let randomState = (Date.now() ^ 0x9e3779b9) >>> 0;

  let view = { scale: 1, offsetX: 0, offsetY: 0 };
  let dragging = false;
  let dragMoved = false;
  let dragStart = { x: 0, y: 0, offsetX: 0, offsetY: 0 };

  let lastFrameTime = performance.now();
  let fpsAccumulator = 0;
  let fpsFrames = 0;
  let displayFps = 0;
  let lastStatsUpdate = 0;

  function rand() {
    randomState ^= randomState << 13;
    randomState ^= randomState >>> 17;
    randomState ^= randomState << 5;
    return (randomState >>> 0) / 4294967296;
  }

  function randInt(max) {
    return Math.floor(rand() * max);
  }

  function clamp(value, min, max) {
    return Math.max(min, Math.min(max, value));
  }

  function indexOf(x, y) {
    return y * worldWidth + x;
  }

  function wrapCoordinate(value, limit) {
    return (value % limit + limit) % limit;
  }

  function resolvePosition(x, y) {
    if (ui.wrapCheck.checked) {
      return [wrapCoordinate(x, worldWidth), wrapCoordinate(y, worldHeight)];
    }
    if (x < 0 || y < 0 || x >= worldWidth || y >= worldHeight) {
      return null;
    }
    return [x, y];
  }

  function randomDNA() {
    const dna = new Uint8Array(DNA_LENGTH);
    for (let i = 0; i < DNA_LENGTH; i += 1) {
      const turn = randInt(4);
      const paint = randInt(4);
      const action = randInt(8);
      dna[i] = turn | (paint << 2) | (action << 4);
    }
    return dna;
  }

  function dnaHash(dna) {
    let hash = 2166136261;
    for (const gene of dna) {
      hash ^= gene;
      hash = Math.imul(hash, 16777619);
    }
    return hash >>> 0;
  }

  function dnaString(dna) {
    return Array.from(dna, (value) => value.toString(16).padStart(2, "0")).join("");
  }

  function speciesColor(dna, alpha = 1) {
    const hash = dnaHash(dna);
    const hue = hash % 360;
    const saturation = 68 + ((hash >>> 9) % 24);
    const lightness = 52 + ((hash >>> 17) % 14);
    return `hsla(${hue}, ${saturation}%, ${lightness}%, ${alpha})`;
  }

  function speciesLabel(dna) {
    return `系統 ${dnaHash(dna).toString(36).toUpperCase().slice(0, 5)}`;
  }

  function mutateDNA(parentDNA) {
    const child = new Uint8Array(parentDNA);
    const mutationRate = Number(ui.mutationRange.value) / 100;
    for (let i = 0; i < child.length; i += 1) {
      if (rand() < mutationRate) {
        const bit = 1 << randInt(7);
        child[i] ^= bit;
      }
      if (rand() < mutationRate * 0.08) {
        child[i] = randInt(128);
      }
    }
    return child;
  }

  function makeCreature(x, y, dna = randomDNA(), energy = 115, generation = 0) {
    return {
      id: nextId++,
      x,
      y,
      dir: randInt(8),
      dna,
      energy,
      age: 0,
      generation,
      alive: true,
    };
  }

  function seedNutrients() {
    nutrient.fill(0);
    trail.fill(0);
    const blobs = Math.max(12, Math.floor((worldWidth * worldHeight) / 900));

    for (let i = 0; i < nutrient.length; i += 1) {
      nutrient[i] = 12 + rand() * 30;
    }

    for (let b = 0; b < blobs; b += 1) {
      const cx = randInt(worldWidth);
      const cy = randInt(worldHeight);
      const radius = 6 + rand() * 22;
      const strength = 90 + rand() * 160;
      const minX = Math.floor(cx - radius);
      const maxX = Math.ceil(cx + radius);
      const minY = Math.floor(cy - radius);
      const maxY = Math.ceil(cy + radius);

      for (let y = minY; y <= maxY; y += 1) {
        for (let x = minX; x <= maxX; x += 1) {
          const px = wrapCoordinate(x, worldWidth);
          const py = wrapCoordinate(y, worldHeight);
          const dx = x - cx;
          const dy = y - cy;
          const distance = Math.sqrt(dx * dx + dy * dy);
          if (distance <= radius) {
            const idx = indexOf(px, py);
            nutrient[idx] = clamp(nutrient[idx] + strength * (1 - distance / radius), 0, 255);
          }
        }
      }
    }
  }

  function resetWorld() {
    const [width, height] = ui.worldSizeSelect.value.split("x").map(Number);
    worldWidth = width;
    worldHeight = height;
    nutrient = new Float32Array(worldWidth * worldHeight);
    trail = new Uint8Array(worldWidth * worldHeight);
    occupied = new Int32Array(worldWidth * worldHeight);
    creatures = [];
    history = [];
    stepCount = 0;
    births = 0;
    deaths = 0;
    selectedId = null;
    randomState = (Date.now() ^ Math.floor(Math.random() * 0xffffffff)) >>> 0;
    seedNutrients();

    const target = Number(ui.initialRange.value);
    const founders = Math.max(5, Math.floor(target / 18));
    const founderDNA = Array.from({ length: founders }, randomDNA);
    let attempts = 0;

    while (creatures.length < target && attempts < target * 20) {
      attempts += 1;
      const x = randInt(worldWidth);
      const y = randInt(worldHeight);
      const idx = indexOf(x, y);
      if (occupied[idx] !== 0) continue;
      let dna = founderDNA[randInt(founderDNA.length)];
      if (rand() < 0.2) dna = mutateDNA(dna);
      const creature = makeCreature(x, y, new Uint8Array(dna), 95 + rand() * 45, 0);
      creatures.push(creature);
      occupied[idx] = creature.id;
    }

    fitView();
    updateInspector();
    updateStats(true);
    render();
  }

  function clearCreatures() {
    creatures = [];
    occupied.fill(0);
    selectedId = null;
    updateInspector();
    updateStats(true);
  }

  function nearbyTarget(creature, seekOccupied) {
    let bestDir = creature.dir;
    let bestScore = -Infinity;

    for (let offset = -2; offset <= 2; offset += 1) {
      const dir = (creature.dir + offset + 8) % 8;
      const [dx, dy] = DIRS[dir];
      const resolved = resolvePosition(creature.x + dx, creature.y + dy);
      if (!resolved) continue;
      const [x, y] = resolved;
      const idx = indexOf(x, y);
      const isOccupied = occupied[idx] !== 0;
      let score;

      if (seekOccupied) {
        score = isOccupied ? 140 : trail[idx] * 0.5 + rand() * 8;
      } else {
        score = isOccupied ? -180 : nutrient[idx] * 1.2 - trail[idx] * 0.08 + rand() * 12;
      }

      if (score > bestScore) {
        bestScore = score;
        bestDir = dir;
      }
    }

    return bestDir;
  }

  function moveCreature(creature, dir = creature.dir, charge = 1.2) {
    const [dx, dy] = DIRS[dir];
    const resolved = resolvePosition(creature.x + dx, creature.y + dy);
    if (!resolved) {
      creature.dir = (creature.dir + 4) % 8;
      creature.energy -= charge * 0.4;
      return false;
    }

    const [nx, ny] = resolved;
    const currentIdx = indexOf(creature.x, creature.y);
    const nextIdx = indexOf(nx, ny);
    if (occupied[nextIdx] !== 0) {
      creature.energy -= charge * 0.45;
      return false;
    }

    occupied[currentIdx] = 0;
    creature.x = nx;
    creature.y = ny;
    creature.dir = dir;
    occupied[nextIdx] = creature.id;
    creature.energy -= charge;
    return true;
  }

  function tryReproduce(creature, newborns, forced = false) {
    if (creatures.length + newborns.length >= MAX_CREATURES) return false;
    const threshold = forced ? 72 : 118;
    if (creature.energy < threshold) return false;

    const choices = [];
    for (let dir = 0; dir < 8; dir += 1) {
      const [dx, dy] = DIRS[dir];
      const resolved = resolvePosition(creature.x + dx, creature.y + dy);
      if (!resolved) continue;
      const [x, y] = resolved;
      if (occupied[indexOf(x, y)] === 0) choices.push([x, y, dir]);
    }
    if (choices.length === 0) return false;

    const [x, y, dir] = choices[randInt(choices.length)];
    const investment = forced ? Math.min(48, creature.energy * 0.46) : Math.min(55, creature.energy * 0.42);
    creature.energy -= investment;
    const child = makeCreature(x, y, mutateDNA(creature.dna), investment + 12, creature.generation + 1);
    child.dir = dir;
    newborns.push(child);
    occupied[indexOf(x, y)] = child.id;
    births += 1;
    return true;
  }

  function interact(creature, action, newborns) {
    const idx = indexOf(creature.x, creature.y);

    switch (action) {
      case 0:
        moveCreature(creature);
        break;
      case 1: {
        const bite = Math.min(nutrient[idx], 18 + creature.dna[6] % 18);
        nutrient[idx] -= bite;
        creature.energy += bite * 0.62 - 0.4;
        if (bite < 3) moveCreature(creature, nearbyTarget(creature, false), 0.95);
        break;
      }
      case 2: {
        const light = 2.1 + (creature.dna[5] & 7) * 0.18;
        creature.energy += light;
        nutrient[idx] = Math.max(0, nutrient[idx] - 0.22);
        creature.energy -= 0.55;
        break;
      }
      case 3:
        if (!tryReproduce(creature, newborns, true)) {
          moveCreature(creature, nearbyTarget(creature, false), 0.9);
        }
        break;
      case 4:
        moveCreature(creature, nearbyTarget(creature, true), 1.35);
        break;
      case 5: {
        const avoidDir = (nearbyTarget(creature, true) + 4) % 8;
        moveCreature(creature, avoidDir, 1.05);
        break;
      }
      case 6:
        creature.energy += 0.65;
        trail[idx] = Math.max(0, trail[idx] - 3);
        break;
      case 7: {
        const firstMove = moveCreature(creature, creature.dir, 1.7);
        if (firstMove) moveCreature(creature, creature.dir, 1.7);
        break;
      }
      default:
        break;
    }
  }

  function simulationStep() {
    if (creatures.length === 0) {
      stepCount += 1;
      regenerateWorld();
      return;
    }

    const order = creatures.slice();
    for (let i = order.length - 1; i > 0; i -= 1) {
      const j = randInt(i + 1);
      [order[i], order[j]] = [order[j], order[i]];
    }

    const newborns = [];

    for (const creature of order) {
      if (!creature.alive) continue;
      creature.age += 1;
      creature.energy -= 0.32 + creature.age * 0.00018;

      const idx = indexOf(creature.x, creature.y);
      const tileState = trail[idx] & 3;
      const energyBand = creature.energy < 45 ? 4 : 0;
      const gene = creature.dna[(tileState + energyBand) % DNA_LENGTH];
      const turn = gene & 3;
      const paint = (gene >>> 2) & 3;
      const action = (gene >>> 4) & 7;

      if (turn === 1) creature.dir = (creature.dir + 1) % 8;
      else if (turn === 2) creature.dir = (creature.dir + 7) % 8;
      else if (turn === 3) creature.dir = (creature.dir + 4) % 8;

      trail[idx] = paint;
      interact(creature, action, newborns);

      if (creature.energy > 155 && rand() < 0.11) {
        tryReproduce(creature, newborns, false);
      }

      if (creature.energy <= 0 || creature.age > 4600 + (creature.dna[7] & 31) * 55) {
        creature.alive = false;
        occupied[indexOf(creature.x, creature.y)] = 0;
        nutrient[indexOf(creature.x, creature.y)] = clamp(
          nutrient[indexOf(creature.x, creature.y)] + 38,
          0,
          255,
        );
        deaths += 1;
      } else {
        creature.energy = Math.min(creature.energy, 220);
      }
    }

    creatures = creatures.filter((creature) => creature.alive);
    creatures.push(...newborns);
    regenerateWorld();
    stepCount += 1;

    if (stepCount % 12 === 0) {
      history.push(creatures.length);
      if (history.length > 240) history.shift();
    }
  }

  function regenerateWorld() {
    const regeneration = Number(ui.nutrientRange.value);
    const samples = Math.max(60, Math.floor(nutrient.length / 45));
    for (let i = 0; i < samples; i += 1) {
      const idx = randInt(nutrient.length);
      const wave = 0.6 + 0.4 * Math.sin(stepCount * 0.0012 + (idx % worldWidth) * 0.08);
      nutrient[idx] = Math.min(255, nutrient[idx] + regeneration * wave * 2.6);
    }

    const fadeSamples = Math.max(40, Math.floor(trail.length / 90));
    for (let i = 0; i < fadeSamples; i += 1) {
      const idx = randInt(trail.length);
      if (trail[idx] > 0 && rand() < 0.22) trail[idx] -= 1;
    }
  }

  function resizeCanvas() {
    const rect = wrap.getBoundingClientRect();
    const dpr = Math.min(window.devicePixelRatio || 1, 2);
    const width = Math.max(320, Math.floor(rect.width));
    const height = Math.max(360, Math.floor(rect.height));
    if (canvas.width !== Math.floor(width * dpr) || canvas.height !== Math.floor(height * dpr)) {
      canvas.width = Math.floor(width * dpr);
      canvas.height = Math.floor(height * dpr);
      canvas.style.width = `${width}px`;
      canvas.style.height = `${height}px`;
    }
    ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
    return { width, height, dpr };
  }

  function fitView() {
    const rect = wrap.getBoundingClientRect();
    const scale = Math.max(1, Math.min(rect.width / worldWidth, rect.height / worldHeight));
    view.scale = scale;
    view.offsetX = (rect.width - worldWidth * scale) / 2;
    view.offsetY = (rect.height - worldHeight * scale) / 2;
  }

  function render() {
    const { width, height } = resizeCanvas();
    ctx.fillStyle = "#020605";
    ctx.fillRect(0, 0, width, height);

    const scale = view.scale;
    const startX = Math.max(0, Math.floor(-view.offsetX / scale));
    const startY = Math.max(0, Math.floor(-view.offsetY / scale));
    const endX = Math.min(worldWidth, Math.ceil((width - view.offsetX) / scale));
    const endY = Math.min(worldHeight, Math.ceil((height - view.offsetY) / scale));

    for (let y = startY; y < endY; y += 1) {
      for (let x = startX; x < endX; x += 1) {
        const idx = indexOf(x, y);
        const n = nutrient[idx] / 255;
        const t = trail[idx];
        let red = 3 + n * 15;
        let green = 10 + n * 69;
        let blue = 9 + n * 39;
        if (t > 0) {
          red += t * 4;
          green += t * 9;
          blue += t * 26;
        }
        ctx.fillStyle = `rgb(${red | 0}, ${green | 0}, ${blue | 0})`;
        ctx.fillRect(view.offsetX + x * scale, view.offsetY + y * scale, Math.ceil(scale + 0.15), Math.ceil(scale + 0.15));
      }
    }

    const creatureSize = Math.max(1.7, scale * 0.78);
    for (const creature of creatures) {
      const px = view.offsetX + (creature.x + 0.5) * scale;
      const py = view.offsetY + (creature.y + 0.5) * scale;
      if (px < -10 || py < -10 || px > width + 10 || py > height + 10) continue;

      ctx.fillStyle = speciesColor(creature.dna, 0.96);
      if (scale >= 3.4) {
        ctx.beginPath();
        ctx.arc(px, py, creatureSize * 0.5, 0, Math.PI * 2);
        ctx.fill();
        const [dx, dy] = DIRS[creature.dir];
        ctx.strokeStyle = "rgba(255,255,255,0.65)";
        ctx.lineWidth = Math.max(0.65, scale * 0.12);
        ctx.beginPath();
        ctx.moveTo(px, py);
        ctx.lineTo(px + dx * creatureSize * 0.58, py + dy * creatureSize * 0.58);
        ctx.stroke();
      } else {
        ctx.fillRect(px - creatureSize * 0.5, py - creatureSize * 0.5, creatureSize, creatureSize);
      }

      if (creature.id === selectedId) {
        ctx.strokeStyle = "rgba(255,255,255,0.95)";
        ctx.lineWidth = Math.max(1, scale * 0.18);
        ctx.strokeRect(px - scale * 0.62, py - scale * 0.62, scale * 1.24, scale * 1.24);
      }
    }
  }

  function drawHistory() {
    const rect = historyCanvas.getBoundingClientRect();
    const dpr = Math.min(window.devicePixelRatio || 1, 2);
    historyCanvas.width = Math.max(1, Math.floor(rect.width * dpr));
    historyCanvas.height = Math.max(1, Math.floor(rect.height * dpr));
    historyCtx.setTransform(dpr, 0, 0, dpr, 0, 0);
    const width = rect.width;
    const height = rect.height;
    historyCtx.clearRect(0, 0, width, height);

    historyCtx.strokeStyle = "rgba(143, 255, 211, 0.12)";
    historyCtx.lineWidth = 1;
    for (let i = 1; i < 4; i += 1) {
      const y = (height / 4) * i;
      historyCtx.beginPath();
      historyCtx.moveTo(0, y);
      historyCtx.lineTo(width, y);
      historyCtx.stroke();
    }

    if (history.length < 2) return;
    const maxPopulation = Math.max(10, ...history);
    historyCtx.strokeStyle = "rgba(105, 245, 189, 0.92)";
    historyCtx.lineWidth = 2;
    historyCtx.beginPath();
    history.forEach((value, index) => {
      const x = (index / (history.length - 1)) * width;
      const y = height - (value / maxPopulation) * (height - 8) - 4;
      if (index === 0) historyCtx.moveTo(x, y);
      else historyCtx.lineTo(x, y);
    });
    historyCtx.stroke();
  }

  function countSpecies() {
    const species = new Set();
    for (const creature of creatures) species.add(dnaHash(creature.dna));
    return species.size;
  }

  function updateStats(force = false) {
    const now = performance.now();
    if (!force && now - lastStatsUpdate < 180) return;
    lastStatsUpdate = now;

    let totalEnergy = 0;
    for (const creature of creatures) totalEnergy += creature.energy;
    ui.stepStat.textContent = stepCount.toLocaleString("ja-JP");
    ui.populationStat.textContent = creatures.length.toLocaleString("ja-JP");
    ui.speciesStat.textContent = countSpecies().toLocaleString("ja-JP");
    ui.energyStat.textContent = creatures.length ? (totalEnergy / creatures.length).toFixed(1) : "0";
    ui.birthStat.textContent = births.toLocaleString("ja-JP");
    ui.deathStat.textContent = deaths.toLocaleString("ja-JP");
    drawHistory();
    updateInspector();
  }

  function decodeRule(gene) {
    return {
      turn: TURN_NAMES[gene & 3],
      paint: (gene >>> 2) & 3,
      action: ACTION_NAMES[(gene >>> 4) & 7],
    };
  }

  function updateInspector() {
    const creature = creatures.find((item) => item.id === selectedId);
    if (!creature) {
      selectedId = null;
      ui.inspectHint.hidden = false;
      ui.inspector.hidden = true;
      return;
    }

    ui.inspectHint.hidden = true;
    ui.inspector.hidden = false;
    const color = speciesColor(creature.dna);
    ui.speciesSwatch.style.background = color;
    ui.speciesSwatch.style.color = color;
    ui.speciesName.textContent = speciesLabel(creature.dna);
    ui.dnaCode.textContent = dnaString(creature.dna);
    ui.ageValue.textContent = creature.age.toLocaleString("ja-JP");
    ui.inspectEnergy.textContent = creature.energy.toFixed(1);
    ui.generationValue.textContent = creature.generation.toLocaleString("ja-JP");
    ui.ruleTable.replaceChildren();

    creature.dna.forEach((gene, index) => {
      const rule = decodeRule(gene);
      const item = document.createElement("div");
      item.className = "rule-item";
      const stateName = index < 4 ? `地面 ${index}` : `低体力・地面 ${index - 4}`;
      item.innerHTML = `<b>${stateName}</b><br>${rule.turn} / 状態${rule.paint}<br>${rule.action}`;
      ui.ruleTable.appendChild(item);
    });
  }

  function canvasToCell(clientX, clientY) {
    const rect = canvas.getBoundingClientRect();
    const x = Math.floor((clientX - rect.left - view.offsetX) / view.scale);
    const y = Math.floor((clientY - rect.top - view.offsetY) / view.scale);
    if (x < 0 || y < 0 || x >= worldWidth || y >= worldHeight) return null;
    return [x, y];
  }

  function addCreatureAt(x, y, dna = randomDNA()) {
    const idx = indexOf(x, y);
    if (occupied[idx] !== 0 || creatures.length >= MAX_CREATURES) return;
    const creature = makeCreature(x, y, dna, 135, 0);
    creatures.push(creature);
    occupied[idx] = creature.id;
    selectedId = creature.id;
    updateStats(true);
  }

  function selectAt(x, y) {
    const id = occupied[indexOf(x, y)];
    if (id !== 0) {
      selectedId = id;
      updateInspector();
      return true;
    }
    return false;
  }

  function serializeWorld() {
    return {
      version: 1,
      worldWidth,
      worldHeight,
      nutrient: Array.from(nutrient, (value) => Math.round(value * 10) / 10),
      trail: Array.from(trail),
      creatures: creatures.map((creature) => ({
        ...creature,
        dna: Array.from(creature.dna),
      })),
      stepCount,
      births,
      deaths,
      nextId,
      history,
      settings: {
        speed: ui.speedRange.value,
        initial: ui.initialRange.value,
        mutation: ui.mutationRange.value,
        regeneration: ui.nutrientRange.value,
        wrap: ui.wrapCheck.checked,
      },
    };
  }

  function saveWorld() {
    try {
      localStorage.setItem(SAVE_KEY, JSON.stringify(serializeWorld()));
      ui.saveBtn.textContent = "保存しました";
      window.setTimeout(() => { ui.saveBtn.textContent = "保存"; }, 1200);
    } catch (error) {
      console.error(error);
      window.alert("保存できませんでした。世界サイズを小さくすると保存できる場合があります。");
    }
  }

  function loadWorld() {
    try {
      const raw = localStorage.getItem(SAVE_KEY);
      if (!raw) {
        window.alert("保存データがありません。");
        return;
      }
      const data = JSON.parse(raw);
      if (data.version !== 1) throw new Error("Unsupported save version");
      worldWidth = data.worldWidth;
      worldHeight = data.worldHeight;
      nutrient = Float32Array.from(data.nutrient);
      trail = Uint8Array.from(data.trail);
      occupied = new Int32Array(worldWidth * worldHeight);
      creatures = data.creatures.map((creature) => ({
        ...creature,
        dna: Uint8Array.from(creature.dna),
        alive: true,
      }));
      for (const creature of creatures) occupied[indexOf(creature.x, creature.y)] = creature.id;
      stepCount = data.stepCount;
      births = data.births;
      deaths = data.deaths;
      nextId = data.nextId;
      history = Array.isArray(data.history) ? data.history : [];
      selectedId = null;
      const setting = data.settings || {};
      if (setting.speed != null) ui.speedRange.value = setting.speed;
      if (setting.initial != null) ui.initialRange.value = setting.initial;
      if (setting.mutation != null) ui.mutationRange.value = setting.mutation;
      if (setting.regeneration != null) ui.nutrientRange.value = setting.regeneration;
      if (setting.wrap != null) ui.wrapCheck.checked = setting.wrap;
      ui.worldSizeSelect.value = `${worldWidth}x${worldHeight}`;
      syncControlLabels();
      fitView();
      updateStats(true);
      render();
    } catch (error) {
      console.error(error);
      window.alert("保存データを読み込めませんでした。");
    }
  }

  function syncControlLabels() {
    ui.speedValue.value = ui.speedRange.value;
    ui.initialValue.value = ui.initialRange.value;
    ui.mutationValue.value = Number(ui.mutationRange.value).toFixed(1);
    ui.nutrientValue.value = Number(ui.nutrientRange.value).toFixed(2);
  }

  function setRunning(value) {
    running = value;
    ui.playBtn.textContent = running ? "⏸ 一時停止" : "▶ 再生";
    ui.runStatus.textContent = running ? "進化中" : "停止中";
    ui.runStatus.style.color = running ? "#69f5bd" : "#8ca9a0";
  }

  function animationLoop(now) {
    const elapsed = now - lastFrameTime;
    lastFrameTime = now;
    fpsAccumulator += elapsed;
    fpsFrames += 1;
    if (fpsAccumulator >= 500) {
      displayFps = Math.round((fpsFrames * 1000) / fpsAccumulator);
      fpsAccumulator = 0;
      fpsFrames = 0;
      ui.fpsLabel.textContent = `${displayFps} FPS`;
    }

    if (running) {
      const steps = Number(ui.speedRange.value);
      for (let i = 0; i < steps; i += 1) simulationStep();
    }

    render();
    updateStats();
    requestAnimationFrame(animationLoop);
  }

  ui.playBtn.addEventListener("click", () => setRunning(!running));
  ui.stepBtn.addEventListener("click", () => {
    simulationStep();
    render();
    updateStats(true);
  });
  ui.resetBtn.addEventListener("click", resetWorld);
  ui.clearBtn.addEventListener("click", clearCreatures);
  ui.saveBtn.addEventListener("click", saveWorld);
  ui.loadBtn.addEventListener("click", loadWorld);
  ui.randomDnaBtn.addEventListener("click", () => {
    const x = randInt(worldWidth);
    const y = randInt(worldHeight);
    addCreatureAt(x, y, randomDNA());
  });

  for (const input of [ui.speedRange, ui.initialRange, ui.mutationRange, ui.nutrientRange]) {
    input.addEventListener("input", syncControlLabels);
  }

  ui.worldSizeSelect.addEventListener("change", resetWorld);

  canvas.addEventListener("pointerdown", (event) => {
    dragging = true;
    dragMoved = false;
    dragStart = {
      x: event.clientX,
      y: event.clientY,
      offsetX: view.offsetX,
      offsetY: view.offsetY,
    };
    canvas.setPointerCapture(event.pointerId);
  });

  canvas.addEventListener("pointermove", (event) => {
    if (!dragging) return;
    const dx = event.clientX - dragStart.x;
    const dy = event.clientY - dragStart.y;
    if (Math.abs(dx) + Math.abs(dy) > 5) dragMoved = true;
    if (dragMoved) {
      view.offsetX = dragStart.offsetX + dx;
      view.offsetY = dragStart.offsetY + dy;
    }
  });

  canvas.addEventListener("pointerup", (event) => {
    if (!dragging) return;
    dragging = false;
    canvas.releasePointerCapture(event.pointerId);
    if (dragMoved) return;
    const cell = canvasToCell(event.clientX, event.clientY);
    if (!cell) return;
    const [x, y] = cell;
    if (event.shiftKey) {
      const idx = indexOf(x, y);
      nutrient[idx] = 255;
      return;
    }
    if (!selectAt(x, y)) addCreatureAt(x, y);
  });

  canvas.addEventListener("pointercancel", () => { dragging = false; });

  canvas.addEventListener("wheel", (event) => {
    event.preventDefault();
    const rect = canvas.getBoundingClientRect();
    const mouseX = event.clientX - rect.left;
    const mouseY = event.clientY - rect.top;
    const worldX = (mouseX - view.offsetX) / view.scale;
    const worldY = (mouseY - view.offsetY) / view.scale;
    const zoom = event.deltaY < 0 ? 1.13 : 0.885;
    const nextScale = clamp(view.scale * zoom, 0.7, 35);
    view.offsetX = mouseX - worldX * nextScale;
    view.offsetY = mouseY - worldY * nextScale;
    view.scale = nextScale;
  }, { passive: false });

  window.addEventListener("resize", () => {
    render();
    drawHistory();
  });

  syncControlLabels();
  resetWorld();
  setRunning(false);
  requestAnimationFrame(animationLoop);
})();
