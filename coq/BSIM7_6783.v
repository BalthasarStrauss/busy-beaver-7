(* BSIM7_6783.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6783) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25250345618642 ops=20443854 p=12 *)
Lemma bsim_6783_00 : halts (TM_from_str "1RB1RE_1LC0LB_1RD1LB_0LE1RC_1LF0RE_1RG---_0RA1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20443870). vm_cast_no_check (eq_refl (Some true)). Qed.
