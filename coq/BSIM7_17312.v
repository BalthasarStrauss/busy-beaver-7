(* BSIM7_17312.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17312) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=45591109644198 ops=20383622 p=12 *)
Lemma bsim_17312_00 : halts (TM_from_str "1RB0LC_1RC1LG_1LD0RB_0LE1LD_1LF0LA_1LB1LC_0RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20383638). vm_cast_no_check (eq_refl (Some true)). Qed.
