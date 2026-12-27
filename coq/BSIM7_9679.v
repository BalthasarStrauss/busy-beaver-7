(* BSIM7_9679.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9679) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=284262402918258 ops=32375978 p=12 *)
Lemma bsim_9679_00 : halts (TM_from_str "1RB1RE_0LC0RB_1LA0LD_1RA0LE_1LF1RE_1LG1LC_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32375994). vm_cast_no_check (eq_refl (Some true)). Qed.
