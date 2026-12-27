(* BSIM7_5976.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5976) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61176013922756 ops=29633411 p=12 *)
Lemma bsim_5976_00 : halts (TM_from_str "1RB1LE_0RC0RD_0RD1RF_1LD1RA_1RC0LE_1RG0LF_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29633427). vm_cast_no_check (eq_refl (Some true)). Qed.
