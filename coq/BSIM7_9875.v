(* BSIM7_9875.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9875) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=152855785628832 ops=43238892 p=12 *)
Lemma bsim_9875_00 : halts (TM_from_str "1RB0RC_1LC0RE_1RA0LD_1LC0LD_1RF1RG_1LA1RC_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43238908). vm_cast_no_check (eq_refl (Some true)). Qed.
