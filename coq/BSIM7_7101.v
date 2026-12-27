(* BSIM7_7101.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7101) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23743825873 ops=22237858 p=6 *)
Lemma bsim_7101_00 : halts (TM_from_str "1RB0RD_1LC1RF_0RF0LD_1LE1LC_1RC0LE_0RA1RG_1RC---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 22237874). vm_cast_no_check (eq_refl (Some true)). Qed.
