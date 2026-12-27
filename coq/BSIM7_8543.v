(* BSIM7_8543.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8543) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4716852339127 ops=22622808 p=8 *)
Lemma bsim_8543_00 : halts (TM_from_str "1RB0RF_1LC1RD_0LE0RB_0RB1RA_1LA1LE_1RG0LB_---0RA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 22622824). vm_cast_no_check (eq_refl (Some true)). Qed.
