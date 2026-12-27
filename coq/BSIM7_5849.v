(* BSIM7_5849.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5849) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=281475161261767 ops=36313528 p=10 *)
Lemma bsim_5849_00 : halts (TM_from_str "1RB0LE_1RC0RA_1LD0RG_1RA1LD_0LF1LA_1RA1RF_1LA---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 36313544). vm_cast_no_check (eq_refl (Some true)). Qed.
