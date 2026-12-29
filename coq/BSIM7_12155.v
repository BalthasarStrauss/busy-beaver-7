(* BSIM7_12155.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12155) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=53867192836255 ops=29745547 p=12 *)
Lemma bsim_12155_00 : halts (TM_from_str "1RB1RF_1RC0RC_1LD1RE_1RG1LC_1RA0LF_0RD1LF_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29745563). vm_cast_no_check (eq_refl (Some true)). Qed.
