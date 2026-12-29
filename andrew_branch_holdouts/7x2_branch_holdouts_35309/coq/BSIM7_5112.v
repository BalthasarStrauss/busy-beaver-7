(* BSIM7_5112.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5112) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=214432419574 ops=74590837 p=6 *)
Lemma bsim_5112_00 : halts (TM_from_str "1RB0RG_1LC1RA_0RD0LC_0LE1RF_1LC---_0RA0RE_1RA0RD") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 74590853). vm_cast_no_check (eq_refl (Some true)). Qed.
