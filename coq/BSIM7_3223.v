(* BSIM7_3223.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3223) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=72266568424 ops=26166416 p=12 *)
Lemma bsim_3223_00 : halts (TM_from_str "1RB0LF_1RC0LD_1LD1LC_1RE0RC_1RG1RA_0RE1LA_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26166432). vm_cast_no_check (eq_refl (Some true)). Qed.
