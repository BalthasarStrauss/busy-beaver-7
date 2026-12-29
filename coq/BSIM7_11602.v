(* BSIM7_11602.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11602) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=70956673797825 ops=36539482 p=10 *)
Lemma bsim_11602_00 : halts (TM_from_str "1RB0RF_1RC0LF_1LD1RG_0RF1LE_0LD1RB_1RE1LB_0RA---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 36539498). vm_cast_no_check (eq_refl (Some true)). Qed.
