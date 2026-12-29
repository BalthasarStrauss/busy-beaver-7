(* BSIM7_2501.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2501) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15906580260733 ops=17141432 p=12 *)
Lemma bsim_2501_00 : halts (TM_from_str "1RB1LE_0LC0RB_0RA1RD_1LA0RF_0LD0LF_1LE1LG_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 17141448). vm_cast_no_check (eq_refl (Some true)). Qed.
