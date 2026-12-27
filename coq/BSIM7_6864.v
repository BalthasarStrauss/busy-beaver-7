(* BSIM7_6864.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6864) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11221344049374 ops=28973134 p=12 *)
Lemma bsim_6864_00 : halts (TM_from_str "1RB1RD_1LC0RA_0LD0LB_1RE0LG_1LF1LB_---1RG_0LE1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28973150). vm_cast_no_check (eq_refl (Some true)). Qed.
