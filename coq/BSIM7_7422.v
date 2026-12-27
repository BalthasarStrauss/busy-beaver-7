(* BSIM7_7422.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7422) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=93969880861335 ops=21558742 p=12 *)
Lemma bsim_7422_00 : halts (TM_from_str "1RB1LE_0RC0RB_0LD0RF_1LD1RE_1RA1LF_1RG0LF_0RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21558758). vm_cast_no_check (eq_refl (Some true)). Qed.
