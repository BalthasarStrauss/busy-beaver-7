(* BSIM7_3127.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3127) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=200386371663484 ops=37601564 p=12 *)
Lemma bsim_3127_00 : halts (TM_from_str "1RB0LC_1RC0RF_1RD1LA_1LE0RG_---1LA_0LB0RE_0LF1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37601580). vm_cast_no_check (eq_refl (Some true)). Qed.
