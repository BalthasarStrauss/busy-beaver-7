(* BSIM7_5481.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5481) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=80009409416311 ops=34804901 p=7 *)
Lemma bsim_5481_00 : halts (TM_from_str "1RB0LD_1RC1RE_1RD1RG_1LE1LG_0RA1LF_1RC0LF_---0RB") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 34804917). vm_cast_no_check (eq_refl (Some true)). Qed.
