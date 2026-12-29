(* BSIM7_13515.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13515) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=62223594334674 ops=24240093 p=10 *)
Lemma bsim_13515_00 : halts (TM_from_str "1RB1LD_1RC1RA_0RD0RG_1LD0LE_1LF0LA_---1RC_1RC1LA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 24240109). vm_cast_no_check (eq_refl (Some true)). Qed.
