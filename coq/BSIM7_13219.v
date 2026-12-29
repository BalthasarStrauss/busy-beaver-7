(* BSIM7_13219.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13219) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=87639828119374 ops=34342108 p=7 *)
Lemma bsim_13219_00 : halts (TM_from_str "1RB0LA_1LC0RF_0LE1LD_0LE1RA_1RC0RA_0RD1RG_0LD---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 34342124). vm_cast_no_check (eq_refl (Some true)). Qed.
