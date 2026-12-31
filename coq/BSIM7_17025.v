(* BSIM7_17025.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17025) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38979866487 ops=23543775 p=12 *)
Lemma bsim_17025_00 : halts (TM_from_str "1RB0LE_1LC1RA_---1RD_1LA1LD_1LF1LA_1RG1RC_0LE0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23543791). vm_cast_no_check (eq_refl (Some true)). Qed.
