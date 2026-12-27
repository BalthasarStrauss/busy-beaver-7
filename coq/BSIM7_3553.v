(* BSIM7_3553.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3553) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50699034317122 ops=31642380 p=10 *)
Lemma bsim_3553_00 : halts (TM_from_str "1RB1RA_0RC1RC_1LD0RE_0LE---_1LG1RF_1LG0LF_0RA1LF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 31642396). vm_cast_no_check (eq_refl (Some true)). Qed.
