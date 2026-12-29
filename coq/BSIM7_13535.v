(* BSIM7_13535.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13535) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=72240714363 ops=26166416 p=12 *)
Lemma bsim_13535_00 : halts (TM_from_str "1RB0LF_1RC0LG_1LD0RD_1RE1LD_---1RA_0RB1LA_1LD0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26166432). vm_cast_no_check (eq_refl (Some true)). Qed.
