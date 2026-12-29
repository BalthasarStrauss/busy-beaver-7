(* BSIM7_2214.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2214) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4905352578416 ops=11000706 p=12 *)
Lemma bsim_2214_00 : halts (TM_from_str "1RB0LD_1RC1LF_0RD0RC_1RE1LG_0LB0RC_0LE0LA_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 11000722). vm_cast_no_check (eq_refl (Some true)). Qed.
