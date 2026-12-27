(* BSIM7_9993.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9993) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=135429281760416 ops=43740786 p=12 *)
Lemma bsim_9993_00 : halts (TM_from_str "1RB0RC_1LA1RF_0RE1LD_0LC0LD_1LA1RG_1RE0RB_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43740802). vm_cast_no_check (eq_refl (Some true)). Qed.
