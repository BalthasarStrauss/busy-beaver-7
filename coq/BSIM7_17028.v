(* BSIM7_17028.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17028) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=91507139822812 ops=23548466 p=9 *)
Lemma bsim_17028_00 : halts (TM_from_str "1RB0LD_0RC0RF_1LD0RE_0LE0LG_1LA0LC_1RB0RF_0RD---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 23548482). vm_cast_no_check (eq_refl (Some true)). Qed.
