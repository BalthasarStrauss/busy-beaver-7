(* BSIM7_12508.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12508) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4704375465156 ops=30092277 p=12 *)
Lemma bsim_12508_00 : halts (TM_from_str "1RB0RD_0RC1RC_1RD0RA_1LE0LD_1RF1LD_---1RG_0RA0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30092293). vm_cast_no_check (eq_refl (Some true)). Qed.
