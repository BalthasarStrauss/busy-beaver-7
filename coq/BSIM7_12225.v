(* BSIM7_12225.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12225) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=281475194819698 ops=39110672 p=11 *)
Lemma bsim_12225_00 : halts (TM_from_str "1RB1RA_1RC0RG_1RD---_1LE1LA_1LF0LE_1LA1LF_1RF1LA") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 39110688). vm_cast_no_check (eq_refl (Some true)). Qed.
