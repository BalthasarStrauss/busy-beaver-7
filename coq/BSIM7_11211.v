(* BSIM7_11211.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11211) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=257570558009459 ops=46574514 p=10 *)
Lemma bsim_11211_00 : halts (TM_from_str "1RB1LD_1RC0RB_0LA1RG_0LE1LD_0RF0RE_1LC1RC_---1RB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 46574530). vm_cast_no_check (eq_refl (Some true)). Qed.
