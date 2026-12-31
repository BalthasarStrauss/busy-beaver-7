(* BSIM7_16024.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16024) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=64046846967151 ops=26791369 p=11 *)
Lemma bsim_16024_00 : halts (TM_from_str "1RB0RF_0RC---_1LD1RG_0RE0LF_1RC1RE_1LD1LC_0RA0LD") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 26791385). vm_cast_no_check (eq_refl (Some true)). Qed.
