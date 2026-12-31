(* BSIM7_17888.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17888) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37782653930909 ops=25093533 p=12 *)
Lemma bsim_17888_00 : halts (TM_from_str "1RB1LD_0RC0RB_1LD1LA_0LE0RF_1LA0LF_0RD1LG_0LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25093549). vm_cast_no_check (eq_refl (Some true)). Qed.
