(* BSIM7_5747.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5747) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=112978114964794 ops=23459689 p=12 *)
Lemma bsim_5747_00 : halts (TM_from_str "1RB0RE_1RC0LB_0RD1RA_1LD1LB_1RF0LF_0RC1RG_---1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23459705). vm_cast_no_check (eq_refl (Some true)). Qed.
