(* BSIM7_15438.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15438) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30217245368307 ops=26504540 p=12 *)
Lemma bsim_15438_00 : halts (TM_from_str "1RB0RE_0RC0LG_1RD1RC_1LE0RA_1RG1RF_---0LB_1LB1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26504556). vm_cast_no_check (eq_refl (Some true)). Qed.
