(* BSIM7_15026.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15026) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=64745839920 ops=21075843 p=12 *)
Lemma bsim_15026_00 : halts (TM_from_str "1RB1LD_1LC0LD_1RA1LB_0LG0LE_1RE0RF_1LC1RF_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21075859). vm_cast_no_check (eq_refl (Some true)). Qed.
