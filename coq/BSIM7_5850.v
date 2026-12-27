(* BSIM7_5850.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5850) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=281475178039023 ops=36313528 p=10 *)
Lemma bsim_5850_00 : halts (TM_from_str "1RB0LF_1RC0RA_1LD0RG_1RA1RE_1RA1LE_0LD1LA_1LA---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 36313544). vm_cast_no_check (eq_refl (Some true)). Qed.
