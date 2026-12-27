(* BSIM7_2630.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2630) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=72403361560141 ops=32954644 p=12 *)
Lemma bsim_2630_00 : halts (TM_from_str "1RB0LD_0RC1RE_1LD1RG_1LA0LF_1RA0RE_0LD0RE_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32954660). vm_cast_no_check (eq_refl (Some true)). Qed.
