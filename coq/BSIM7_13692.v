(* BSIM7_13692.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13692) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35431656798816 ops=20885170 p=12 *)
Lemma bsim_13692_00 : halts (TM_from_str "1RB0LE_1RC1RB_1RD0RF_1LA0RA_0LF0LA_0LB0RG_0RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20885186). vm_cast_no_check (eq_refl (Some true)). Qed.
