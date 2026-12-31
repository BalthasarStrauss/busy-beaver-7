(* BSIM7_15610.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15610) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=101321583877934 ops=26803983 p=12 *)
Lemma bsim_15610_00 : halts (TM_from_str "1RB1LD_1LC0RF_1LE0RA_0LB1LG_1LA0RB_1RB0RF_0LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26803999). vm_cast_no_check (eq_refl (Some true)). Qed.
