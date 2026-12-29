(* BSIM7_13597.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13597) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=24721071308118 ops=21533149 p=12 *)
Lemma bsim_13597_00 : halts (TM_from_str "1RB1LF_1LC0RA_1LD0LB_0LE0LG_1LA1LB_0RB1LG_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21533165). vm_cast_no_check (eq_refl (Some true)). Qed.
