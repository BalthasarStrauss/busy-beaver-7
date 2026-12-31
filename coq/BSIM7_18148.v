(* BSIM7_18148.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18148) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=100929915247 ops=20327137 p=12 *)
Lemma bsim_18148_00 : halts (TM_from_str "1RB1LF_1LC0RD_0LD1LB_0RA0LE_1RD0LG_0RF0RE_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20327153). vm_cast_no_check (eq_refl (Some true)). Qed.
