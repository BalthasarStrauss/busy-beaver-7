(* BSIM7_17110.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17110) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=47024828754200 ops=23683999 p=12 *)
Lemma bsim_17110_00 : halts (TM_from_str "1RB0RE_1RC0LB_1LD0RE_---1LB_0RF1RF_0RG1RE_1RA1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23684015). vm_cast_no_check (eq_refl (Some true)). Qed.
