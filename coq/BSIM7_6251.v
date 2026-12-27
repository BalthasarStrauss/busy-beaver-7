(* BSIM7_6251.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6251) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=198651761879970 ops=38038095 p=12 *)
Lemma bsim_6251_00 : halts (TM_from_str "1RB1RG_1RC0LE_1LD0RF_1LB0RE_1LD1LC_---1RG_1RE0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38038111). vm_cast_no_check (eq_refl (Some true)). Qed.
