(* BSIM7_5251.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5251) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30910423201 ops=27723501 p=12 *)
Lemma bsim_5251_00 : halts (TM_from_str "1RB---_1LC1LB_1LE0RD_0LG0RC_0RF0LG_0RB1RF_1LA0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27723517). vm_cast_no_check (eq_refl (Some true)). Qed.
