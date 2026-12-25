(* BSIM7_1035.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1035) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=224222370869 ops=81984476 p=12 *)
Lemma bsim_1035_00 : halts (TM_from_str "1RB1LE_1LC0RF_---1LD_1LE1LC_1RA1RF_1RE1LG_0RG0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 81984492). vm_cast_no_check (eq_refl (Some true)). Qed.
