(* BSIM7_2912.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2912) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=69080756442431 ops=20751315 p=12 *)
Lemma bsim_2912_00 : halts (TM_from_str "1RB0LE_1RC---_1RD1RG_1LA0RA_1LG0RF_0LF0LC_1RC0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20751331). vm_cast_no_check (eq_refl (Some true)). Qed.
