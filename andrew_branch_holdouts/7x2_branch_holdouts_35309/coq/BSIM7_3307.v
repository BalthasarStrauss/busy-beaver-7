(* BSIM7_3307.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3307) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11917972884 ops=28872015 p=9 *)
Lemma bsim_3307_00 : halts (TM_from_str "1RB1LB_1RC0LC_1LD1RE_1LB0LD_0RA1RF_0RG---_1LD1RD") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 28872031). vm_cast_no_check (eq_refl (Some true)). Qed.
