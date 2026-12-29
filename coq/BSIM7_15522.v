(* BSIM7_15522.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15522) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=69211344117 ops=26695312 p=12 *)
Lemma bsim_15522_00 : halts (TM_from_str "1RB1LE_0LC1RA_1LD1LB_0RE1LG_1RF0RA_---0RC_1LF1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26695328). vm_cast_no_check (eq_refl (Some true)). Qed.
