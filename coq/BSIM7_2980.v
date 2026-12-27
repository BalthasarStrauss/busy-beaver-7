(* BSIM7_2980.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2980) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=48630275854168 ops=26716927 p=12 *)
Lemma bsim_2980_00 : halts (TM_from_str "1RB0RE_1LC1RG_1RD0LC_0RE0RA_0LF1RA_1LC---_0RD1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26716943). vm_cast_no_check (eq_refl (Some true)). Qed.
