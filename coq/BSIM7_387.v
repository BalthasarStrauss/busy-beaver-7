(* BSIM7_387.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 387) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=370970242447 ops=75806621 p=12 *)
Lemma bsim_387_00 : halts (TM_from_str "1RB1RC_1LC1RD_1LE0LD_1LC1RF_1RF1LC_0RA1RG_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 75806637). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=370933011289 ops=75807305 p=12 *)
Lemma bsim_387_01 : halts (TM_from_str "1RB1RC_1LC1RF_1LD0LB_1LE1LC_0RE1RF_0RA1RG_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 75807321). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=370933021225 ops=75807336 p=12 *)
Lemma bsim_387_02 : halts (TM_from_str "1RB1LG_1LC---_1RF1RD_1RC0RE_1RD1LG_0LA1LD_0LF1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 75807352). vm_cast_no_check (eq_refl (Some true)). Qed.
