(* BSIM7_5640.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5640) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=62967416940 ops=34883196 p=8 *)
Lemma bsim_5640_00 : halts (TM_from_str "1RB0LF_0RC0RB_0LD1LA_1LC0LE_0LA0LG_1RD0RG_1LA---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 34883212). vm_cast_no_check (eq_refl (Some true)). Qed.
