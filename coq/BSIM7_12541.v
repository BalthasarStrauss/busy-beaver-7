(* BSIM7_12541.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12541) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=165098915330632 ops=34747329 p=12 *)
Lemma bsim_12541_00 : halts (TM_from_str "1RB0RE_1LC1RA_0RG0LD_1RA0LA_0LD0RF_0LD0RC_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34747345). vm_cast_no_check (eq_refl (Some true)). Qed.
