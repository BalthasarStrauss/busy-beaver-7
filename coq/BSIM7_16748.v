(* BSIM7_16748.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16748) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=115568991515431 ops=22859263 p=9 *)
Lemma bsim_16748_00 : halts (TM_from_str "1RB0RG_0RC1RC_1RD1RC_1LE0RA_1LB0LF_1LE1RF_---0LB") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 22859279). vm_cast_no_check (eq_refl (Some true)). Qed.
