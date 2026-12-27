(* BSIM7_6443.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6443) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=45754732135439 ops=29072577 p=12 *)
Lemma bsim_6443_00 : halts (TM_from_str "1RB0RA_1LC0RA_1LA0LD_1LE---_1RA1LF_1LG0LB_0RC1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29072593). vm_cast_no_check (eq_refl (Some true)). Qed.
