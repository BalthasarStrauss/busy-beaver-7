(* BSIM7_5535.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5535) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43042431459146 ops=21652769 p=12 *)
Lemma bsim_5535_00 : halts (TM_from_str "1RB0RD_1LC0RF_1RE1RA_1RC0LF_1LD0LE_1RG0RB_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21652785). vm_cast_no_check (eq_refl (Some true)). Qed.
