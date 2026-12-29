(* BSIM7_15064.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15064) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7301545669565 ops=25172760 p=12 *)
Lemma bsim_15064_00 : halts (TM_from_str "1RB0RF_1LC0RA_0LD0RD_1LF0LE_1LB0LE_1RB1LG_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25172776). vm_cast_no_check (eq_refl (Some true)). Qed.
