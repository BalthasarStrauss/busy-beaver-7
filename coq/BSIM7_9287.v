(* BSIM7_9287.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9287) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=191559138054548 ops=41682532 p=12 *)
Lemma bsim_9287_00 : halts (TM_from_str "1RB1RC_0RC---_1RD0RA_0RE0LD_1LF1RE_1LG0RA_1RF0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41682548). vm_cast_no_check (eq_refl (Some true)). Qed.
