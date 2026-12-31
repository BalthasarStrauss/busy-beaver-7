(* BSIM7_15748.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15748) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=67379507684396 ops=27357558 p=10 *)
Lemma bsim_15748_00 : halts (TM_from_str "1RB0RC_0RC0RF_1LD0LE_0LE1RC_1RF1LD_1RG---_1LG0RA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 27357574). vm_cast_no_check (eq_refl (Some true)). Qed.
