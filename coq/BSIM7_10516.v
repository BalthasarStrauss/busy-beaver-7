(* BSIM7_10516.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10516) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25861065950 ops=44789280 p=8 *)
Lemma bsim_10516_00 : halts (TM_from_str "1RB0RD_1LC0RF_1RB0LD_1LE1RG_1LB0LB_0LG0RA_0RC---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 44789296). vm_cast_no_check (eq_refl (Some true)). Qed.
