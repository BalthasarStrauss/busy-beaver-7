(* BSIM7_8510.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8510) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=127710020020833 ops=40234428 p=12 *)
Lemma bsim_8510_00 : halts (TM_from_str "1RB1RE_1RC---_0RD0RA_1RE1RG_1LF0RC_0LA0LF_1RD1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40234444). vm_cast_no_check (eq_refl (Some true)). Qed.
