(* BSIM7_1879.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1879) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26656110492299 ops=27162092 p=12 *)
Lemma bsim_1879_00 : halts (TM_from_str "1RB0RG_1RC---_0RD0RE_0LE1RA_1LF0RG_1LG0LF_1RC0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27162108). vm_cast_no_check (eq_refl (Some true)). Qed.
