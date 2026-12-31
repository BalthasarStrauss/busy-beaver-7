(* BSIM7_15819.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15819) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22004516839 ops=27461290 p=12 *)
Lemma bsim_15819_00 : halts (TM_from_str "1RB0RB_0RC1RD_1LD---_1LE0LB_0LG0RF_1RG1RE_1LA0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27461306). vm_cast_no_check (eq_refl (Some true)). Qed.
