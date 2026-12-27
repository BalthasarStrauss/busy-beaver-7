(* BSIM7_5269.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5269) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4241485261853 ops=29850220 p=8 *)
Lemma bsim_5269_00 : halts (TM_from_str "1RB0LB_1LC1LG_0RC0LD_1LE0RE_1RD1RF_0RD1LA_1LE---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 29850236). vm_cast_no_check (eq_refl (Some true)). Qed.
