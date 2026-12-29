(* BSIM7_12438.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12438) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=41839245645203 ops=21576813 p=9 *)
Lemma bsim_12438_00 : halts (TM_from_str "1RB---_0LB0RC_1RD1LG_1RE0RE_1RF0LF_1LB1RA_0LC0LG") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 21576829). vm_cast_no_check (eq_refl (Some true)). Qed.
