(* BSIM7_9876.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9876) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=152855792244614 ops=43238892 p=12 *)
Lemma bsim_9876_00 : halts (TM_from_str "1RB0RD_1LC0RE_1LD0LC_1RA0LC_1RF0RG_1LA1RD_1LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43238908). vm_cast_no_check (eq_refl (Some true)). Qed.
