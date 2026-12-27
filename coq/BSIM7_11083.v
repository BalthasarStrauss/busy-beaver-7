(* BSIM7_11083.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11083) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=83130654015413 ops=29958575 p=12 *)
Lemma bsim_11083_00 : halts (TM_from_str "1RB1LC_1LA0RF_1RD---_1LB1LE_1LG0LD_0LC1RG_1LA0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29958591). vm_cast_no_check (eq_refl (Some true)). Qed.
