(* BSIM7_18630.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18630) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26062598818503 ops=23999996 p=12 *)
Lemma bsim_18630_00 : halts (TM_from_str "1RB1LA_1LC1RE_0RD0LC_0LB1RD_0RA1RF_0RG---_0RB1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24000012). vm_cast_no_check (eq_refl (Some true)). Qed.
