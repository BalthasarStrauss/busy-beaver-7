(* BSIM7_12710.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12710) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=62371202209770 ops=31662697 p=12 *)
Lemma bsim_12710_00 : halts (TM_from_str "1RB1RA_1RC0RE_0RD1RA_1LD1RE_1LC0LF_---1LG_0LE0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31662713). vm_cast_no_check (eq_refl (Some true)). Qed.
