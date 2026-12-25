(* BSIM7_1009.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1009) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13453274691102 ops=36655447 p=9 *)
Lemma bsim_1009_00 : halts (TM_from_str "1RB1LE_1LC0RF_0RD1RC_1RE1RB_0LA1LE_0RG1RD_---1RA") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 36655463). vm_cast_no_check (eq_refl (Some true)). Qed.
