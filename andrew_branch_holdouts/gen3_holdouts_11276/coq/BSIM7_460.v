(* BSIM7_460.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 460) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3192645927729 ops=7685952 p=12 *)
Lemma bsim_460_00 : halts (TM_from_str "1RB0LD_0RC1RG_0RD1RC_1LE1RF_1LF0LE_1RC0RA_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 7685968). vm_cast_no_check (eq_refl (Some true)). Qed.
