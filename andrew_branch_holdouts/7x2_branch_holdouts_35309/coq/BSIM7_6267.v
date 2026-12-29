(* BSIM7_6267.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6267) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11725759551 ops=106354181 p=11 *)
Lemma bsim_6267_00 : halts (TM_from_str "1RB1LF_1RC0RB_1LD0LF_1RB1LE_1LC0LD_0LG1RB_0LA---") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 106354197). vm_cast_no_check (eq_refl (Some true)). Qed.
