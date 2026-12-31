(* BSIM7_16158.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16158) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=65835201274 ops=20598385 p=6 *)
Lemma bsim_16158_00 : halts (TM_from_str "1RB1RE_0LC1RF_0LD1LD_1LE0LE_0RB0LA_0RA1RG_1RD---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 20598401). vm_cast_no_check (eq_refl (Some true)). Qed.
