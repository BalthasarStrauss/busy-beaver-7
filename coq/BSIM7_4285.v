(* BSIM7_4285.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4285) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=157186219031476 ops=23042101 p=12 *)
Lemma bsim_4285_00 : halts (TM_from_str "1RB0LC_1LA1RC_1LD1LG_1LE1LD_0LF1LA_0RA1LF_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23042117). vm_cast_no_check (eq_refl (Some true)). Qed.
