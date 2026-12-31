(* BSIM7_16975.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16975) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=127245954160206 ops=20306528 p=12 *)
Lemma bsim_16975_00 : halts (TM_from_str "1RB1RA_1LC1RF_1RA1RD_---0RE_0LF1RE_1LG0RC_1RC0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20306544). vm_cast_no_check (eq_refl (Some true)). Qed.
