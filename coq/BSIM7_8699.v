(* BSIM7_8699.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8699) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=32701960179 ops=40419652 p=8 *)
Lemma bsim_8699_00 : halts (TM_from_str "1RB0RA_1LC1RF_1LE0RD_1LB1RC_1RA0LC_0LG1RG_---0RE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 40419668). vm_cast_no_check (eq_refl (Some true)). Qed.
