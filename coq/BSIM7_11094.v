(* BSIM7_11094.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11094) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1526759834988 ops=31256660 p=8 *)
Lemma bsim_11094_00 : halts (TM_from_str "1RB0RA_1LC1LG_0LA0LD_1LE1RC_1LF1LB_1RA1LE_---1RD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 31256676). vm_cast_no_check (eq_refl (Some true)). Qed.
