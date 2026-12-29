(* BSIM7_3312.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3312) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22018658974644 ops=28998636 p=12 *)
Lemma bsim_3312_00 : halts (TM_from_str "1RB1LE_1LC0RD_1LA0LC_1RB0RD_0LA0LF_0LD0LG_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28998652). vm_cast_no_check (eq_refl (Some true)). Qed.
