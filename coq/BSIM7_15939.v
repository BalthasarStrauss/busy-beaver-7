(* BSIM7_15939.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15939) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51588115659708 ops=27786313 p=12 *)
Lemma bsim_15939_00 : halts (TM_from_str "1RB1LG_0RC1LB_0RD0LF_1LE1LF_1LA1LD_1RC0RB_0LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27786329). vm_cast_no_check (eq_refl (Some true)). Qed.
