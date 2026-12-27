(* BSIM7_10224.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10224) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=101037751519242 ops=43814422 p=12 *)
Lemma bsim_10224_00 : halts (TM_from_str "1RB0LG_0LC1LB_1RD1LA_0LE0LG_1RB1RF_0RE0RF_0LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43814438). vm_cast_no_check (eq_refl (Some true)). Qed.
