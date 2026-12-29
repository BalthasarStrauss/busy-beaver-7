(* BSIM7_13290.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13290) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=494780924569983 ops=41779402 p=12 *)
Lemma bsim_13290_00 : halts (TM_from_str "1RB1LB_1LC0RF_---1LD_0RD0LE_1RA0LG_1RE1RB_0LC1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41779418). vm_cast_no_check (eq_refl (Some true)). Qed.
