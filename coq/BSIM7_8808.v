(* BSIM7_8808.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8808) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=139791496617429 ops=40619282 p=12 *)
Lemma bsim_8808_00 : halts (TM_from_str "1RB0LE_0RC1RD_1LD1RF_1LE0RA_1RA1LA_1RB1RG_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40619298). vm_cast_no_check (eq_refl (Some true)). Qed.
