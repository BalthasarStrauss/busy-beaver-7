(* BSIM7_11450.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11450) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=85654725282377 ops=47434349 p=10 *)
Lemma bsim_11450_00 : halts (TM_from_str "1RB0LE_0RC0RA_0RD1RA_1LE0RF_1LA0LD_1RG---_0RE1LG") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 47434365). vm_cast_no_check (eq_refl (Some true)). Qed.
