(* BSIM7_3703.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3703) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=317644470838 ops=25926424 p=2 *)
Lemma bsim_3703_00 : halts (TM_from_str "1RB1RE_0LC0RB_0RA0LD_1LC1LG_1LF1LD_0RE0LE_1RB---") c0.
Proof. apply (accel_halts _ 2 (N.to_nat 200000) 25926440). vm_cast_no_check (eq_refl (Some true)). Qed.
