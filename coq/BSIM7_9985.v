(* BSIM7_9985.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9985) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=65096787300293 ops=43719172 p=12 *)
Lemma bsim_9985_00 : halts (TM_from_str "1RB1LC_1LA0RE_0LD1LB_1LA0LF_1RB0RE_1LD0LG_0LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43719188). vm_cast_no_check (eq_refl (Some true)). Qed.
