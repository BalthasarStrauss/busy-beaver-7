(* BSIM7_10917.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10917) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=70512373254240 ops=46040927 p=10 *)
Lemma bsim_10917_00 : halts (TM_from_str "1RB0RE_1LC---_1LD1LC_1RA0LC_1RF1RC_0RA0RG_0RA1RD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 46040943). vm_cast_no_check (eq_refl (Some true)). Qed.
