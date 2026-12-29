(* BSIM7_1583.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1583) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=118661411514 ops=3196256 p=12 *)
Lemma bsim_1583_00 : halts (TM_from_str "1RB1LB_1LC0RE_0LD1RD_1LE0LA_1RB1LF_0RB0LG_0LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 3196272). vm_cast_no_check (eq_refl (Some true)). Qed.
