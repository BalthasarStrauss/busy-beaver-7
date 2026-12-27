(* BSIM7_5880.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5880) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51456580431134 ops=36831422 p=12 *)
Lemma bsim_5880_00 : halts (TM_from_str "1RB0RG_0RC0RE_1LD0LC_0LE1LC_1RA0LF_0RB0RA_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36831438). vm_cast_no_check (eq_refl (Some true)). Qed.
