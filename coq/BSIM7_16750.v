(* BSIM7_16750.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16750) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16126077481957 ops=22878642 p=9 *)
Lemma bsim_16750_00 : halts (TM_from_str "1RB0LF_0RC1RA_1LD0RA_0LD1LE_0LA0LE_1LE1LG_---1LF") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 22878658). vm_cast_no_check (eq_refl (Some true)). Qed.
