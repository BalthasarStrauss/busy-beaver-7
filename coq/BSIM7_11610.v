(* BSIM7_11610.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11610) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=150047150475614 ops=38515937 p=12 *)
Lemma bsim_11610_00 : halts (TM_from_str "1RB1LB_1RC1RF_0RD0RE_1LE1LG_1LA0RD_---0RB_0LD1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38515953). vm_cast_no_check (eq_refl (Some true)). Qed.
