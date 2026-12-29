(* BSIM7_12102.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12102) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26947216923177 ops=23100776 p=12 *)
Lemma bsim_12102_00 : halts (TM_from_str "1RB1LE_1RC0RB_1LD0LD_0LA0RA_1LF0LG_0LA1LC_0LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23100792). vm_cast_no_check (eq_refl (Some true)). Qed.
