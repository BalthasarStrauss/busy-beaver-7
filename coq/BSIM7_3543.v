(* BSIM7_3543.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3543) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=137827455231567 ops=30406579 p=12 *)
Lemma bsim_3543_00 : halts (TM_from_str "1RB---_0RC0RE_1LD1RA_0LE0LD_0RG1LF_0LC1RC_1RB0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30406595). vm_cast_no_check (eq_refl (Some true)). Qed.
