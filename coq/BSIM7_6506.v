(* BSIM7_6506.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6506) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=115568969844783 ops=22859263 p=9 *)
Lemma bsim_6506_00 : halts (TM_from_str "1RB0RG_0RC1RC_1RD1RC_1LE0RA_1LB0LF_1LE1RF_---1RD") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 22859279). vm_cast_no_check (eq_refl (Some true)). Qed.
