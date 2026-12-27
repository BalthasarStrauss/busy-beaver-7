(* BSIM7_7091.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7091) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29789626964 ops=20941637 p=12 *)
Lemma bsim_7091_00 : halts (TM_from_str "1RB0RD_1RC---_1RD0RG_1LD0LE_1RF1LE_1RC0RA_1RA1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20941653). vm_cast_no_check (eq_refl (Some true)). Qed.
