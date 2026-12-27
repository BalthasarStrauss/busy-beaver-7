(* BSIM7_10146.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10146) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27816179059051 ops=32505097 p=12 *)
Lemma bsim_10146_00 : halts (TM_from_str "1RB0LE_0RC1RG_1LD0RD_1RE0LF_1RA1RC_0LA1RF_0RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32505113). vm_cast_no_check (eq_refl (Some true)). Qed.
