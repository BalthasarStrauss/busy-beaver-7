(* BSIM7_10167.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10167) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=137098747140 ops=36152159 p=12 *)
Lemma bsim_10167_00 : halts (TM_from_str "1RB1LD_1LC0RC_1RD0RD_1LA0LE_1LB1RF_1RE0RG_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36152175). vm_cast_no_check (eq_refl (Some true)). Qed.
