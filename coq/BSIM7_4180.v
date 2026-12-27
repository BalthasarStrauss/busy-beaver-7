(* BSIM7_4180.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4180) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=46635407268065 ops=23360737 p=12 *)
Lemma bsim_4180_00 : halts (TM_from_str "1RB0LD_1RC0LF_0RD0RC_1LE0RB_0LB0LG_1LA1LB_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23360753). vm_cast_no_check (eq_refl (Some true)). Qed.
