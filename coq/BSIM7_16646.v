(* BSIM7_16646.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16646) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=44036581804 ops=22608263 p=12 *)
Lemma bsim_16646_00 : halts (TM_from_str "1RB---_1LC1RC_0RE0LD_1LB1LG_0RG1RF_0LB0RA_0LD1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22608279). vm_cast_no_check (eq_refl (Some true)). Qed.
