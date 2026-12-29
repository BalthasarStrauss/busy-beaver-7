(* BSIM7_13303.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13303) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=21985198493 ops=21347542 p=10 *)
Lemma bsim_13303_00 : halts (TM_from_str "1RB0LE_0LC0RF_1RD1LC_1LE1RA_0RB1LD_1RG1RF_1RA---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 21347558). vm_cast_no_check (eq_refl (Some true)). Qed.
