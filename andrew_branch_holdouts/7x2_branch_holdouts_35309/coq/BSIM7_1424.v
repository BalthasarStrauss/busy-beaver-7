(* BSIM7_1424.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1424) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=260635077643 ops=2399470 p=12 *)
Lemma bsim_1424_00 : halts (TM_from_str "1RB1LA_0LC1RE_1LD1RC_0RB0LD_0RA1RF_0RG---_0RF0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 2399486). vm_cast_no_check (eq_refl (Some true)). Qed.
