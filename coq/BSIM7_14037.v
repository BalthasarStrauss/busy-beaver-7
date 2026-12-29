(* BSIM7_14037.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14037) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=142216111219190 ops=20306528 p=12 *)
Lemma bsim_14037_00 : halts (TM_from_str "1RB1RC_1LA1RB_---1RD_0RE1RF_0LF1RE_1LG0RA_0RB0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20306544). vm_cast_no_check (eq_refl (Some true)). Qed.
