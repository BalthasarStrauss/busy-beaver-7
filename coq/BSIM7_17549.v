(* BSIM7_17549.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17549) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=138705916216453 ops=22336523 p=7 *)
Lemma bsim_17549_00 : halts (TM_from_str "1RB1LC_1RC1LD_1LB1RG_1RE0LD_0LB0RF_1RA---_1RF0LE") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 22336539). vm_cast_no_check (eq_refl (Some true)). Qed.
