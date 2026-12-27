(* BSIM7_7875.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7875) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=125090059608790 ops=32973333 p=12 *)
Lemma bsim_7875_00 : halts (TM_from_str "1RB0LD_1LC0RB_0LE1LD_1LA0LD_0RA1LF_0LC1LG_1LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32973349). vm_cast_no_check (eq_refl (Some true)). Qed.
