(* BSIM7_14202.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14202) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17403321695989 ops=24473099 p=10 *)
Lemma bsim_14202_00 : halts (TM_from_str "1RB0LF_1LC1RB_0RD1RC_1LE0RB_1LA1RA_---1LG_1LD1LE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 24473115). vm_cast_no_check (eq_refl (Some true)). Qed.
