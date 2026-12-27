(* BSIM7_5361.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5361) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=66039547170411 ops=21586140 p=12 *)
Lemma bsim_5361_00 : halts (TM_from_str "1RB0RG_0RC---_1LD1RA_1LE1LC_1LF0LD_0LA1LC_1RA0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21586156). vm_cast_no_check (eq_refl (Some true)). Qed.
