(* BSIM7_11258.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11258) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=212358841924179 ops=46748507 p=9 *)
Lemma bsim_11258_00 : halts (TM_from_str "1RB1LG_1RC0RB_1LD0LF_1LE0LD_0LF1LC_1LA0RF_0LB---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 46748523). vm_cast_no_check (eq_refl (Some true)). Qed.
