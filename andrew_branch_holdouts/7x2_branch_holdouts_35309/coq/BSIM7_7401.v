(* BSIM7_7401.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7401) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51137443453 ops=311489315 p=12 *)
Lemma bsim_7401_00 : halts (TM_from_str "1RB1LF_1RC0LB_1RD---_1RE1RC_1LA0RA_0LE1RG_1LF0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 311489331). vm_cast_no_check (eq_refl (Some true)). Qed.
