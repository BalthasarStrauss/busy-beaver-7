(* BSIM7_7062.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7062) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22415242155 ops=36743609 p=10 *)
Lemma bsim_7062_00 : halts (TM_from_str "1RB1LA_1RC1LD_1LA0RE_1LF0LA_0RG0RD_0RA---_1LD1RE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 36743625). vm_cast_no_check (eq_refl (Some true)). Qed.
