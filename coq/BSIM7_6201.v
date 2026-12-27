(* BSIM7_6201.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6201) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=150289850707198 ops=37601564 p=12 *)
Lemma bsim_6201_00 : halts (TM_from_str "1RB0LC_1RC1LE_1RD1LA_1LC0RG_0LB1RF_---0RE_0LC1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37601580). vm_cast_no_check (eq_refl (Some true)). Qed.
