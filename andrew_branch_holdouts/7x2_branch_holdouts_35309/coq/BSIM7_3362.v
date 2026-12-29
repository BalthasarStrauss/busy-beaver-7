(* BSIM7_3362.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3362) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=62152726402860 ops=29877760 p=12 *)
Lemma bsim_3362_00 : halts (TM_from_str "1RB1RD_1RC1LD_1LD0RA_1RE0LD_1RF1RG_0LB0LC_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29877776). vm_cast_no_check (eq_refl (Some true)). Qed.
