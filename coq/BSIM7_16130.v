(* BSIM7_16130.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16130) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1837455724714 ops=20322391 p=10 *)
Lemma bsim_16130_00 : halts (TM_from_str "1RB0RE_1LC0RA_1LD0LB_1RA1LF_1LG1RA_1RD0LC_1LE---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 20322407). vm_cast_no_check (eq_refl (Some true)). Qed.
