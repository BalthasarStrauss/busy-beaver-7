(* BSIM7_6272.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6272) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=123145340060963 ops=22086644 p=12 *)
Lemma bsim_6272_00 : halts (TM_from_str "1RB1RG_1RC0RA_1LD0RF_1RE0LE_1RA1LC_0LD0LB_0RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22086660). vm_cast_no_check (eq_refl (Some true)). Qed.
