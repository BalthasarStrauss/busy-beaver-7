(* BSIM7_121.v — 2 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 121) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=195868709277976 ops=70589281 p=10 *)
Lemma bsim_121_00 : halts (TM_from_str "1RB0RF_1RC0LD_0RD1RG_1LE1RF_1LA0LE_1RA0LD_1RA---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 70589297). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=41862470182 ops=91740702 p=12 *)
Lemma bsim_121_01 : halts (TM_from_str "1RB0LE_1RC---_1RD1RA_0RE1RC_1LF1RD_0LA1LG_1RF1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 91740718). vm_cast_no_check (eq_refl (Some true)). Qed.
