(* BSIM7_9201.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9201) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=83400167086657 ops=38400412 p=12 *)
Lemma bsim_9201_00 : halts (TM_from_str "1RB1LA_1LC1RG_0RD0LC_0LE1RF_0RF---_0LB0RE_0RA1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38400428). vm_cast_no_check (eq_refl (Some true)). Qed.
