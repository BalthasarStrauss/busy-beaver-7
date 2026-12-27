(* BSIM7_5136.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5136) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=90344496129 ops=26166416 p=12 *)
Lemma bsim_5136_00 : halts (TM_from_str "1RB0LF_1RC1LC_1LD0RD_1RG0LE_0RC1RF_0RB1LA_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26166432). vm_cast_no_check (eq_refl (Some true)). Qed.
