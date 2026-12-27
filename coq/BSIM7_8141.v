(* BSIM7_8141.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8141) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=24435868428 ops=36496030 p=12 *)
Lemma bsim_8141_00 : halts (TM_from_str "1RB1RA_1RC0RF_0LC1LD_0LE0LB_1LF0RA_1RE0LG_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36496046). vm_cast_no_check (eq_refl (Some true)). Qed.
