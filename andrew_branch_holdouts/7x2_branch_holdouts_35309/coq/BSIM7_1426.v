(* BSIM7_1426.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1426) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=260635077643 ops=2399470 p=12 *)
Lemma bsim_1426_00 : halts (TM_from_str "1RB1LA_1LC1RE_0RD0LC_0LB1RD_0RA1RF_0RG---_0RF0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 2399486). vm_cast_no_check (eq_refl (Some true)). Qed.
