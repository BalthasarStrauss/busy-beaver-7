(* BSIM7_16392.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16392) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=56415064636524 ops=21609684 p=12 *)
Lemma bsim_16392_00 : halts (TM_from_str "1RB1RC_1LC0RE_1LD0LC_1RB0LA_0RA1RF_0RG1LC_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21609700). vm_cast_no_check (eq_refl (Some true)). Qed.
