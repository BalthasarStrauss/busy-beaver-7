(* BSIM7_10287.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10287) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=83391411332 ops=43902669 p=12 *)
Lemma bsim_10287_00 : halts (TM_from_str "1RB0RD_0RC1RA_1RD1RE_0LE1RA_0LA1LF_0LG1LC_---1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43902685). vm_cast_no_check (eq_refl (Some true)). Qed.
