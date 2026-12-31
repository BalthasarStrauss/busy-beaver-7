(* BSIM7_18560.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18560) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=91507139822817 ops=23548466 p=9 *)
Lemma bsim_18560_00 : halts (TM_from_str "1RB0RE_1LC0RF_0LE0LD_1LC0LD_1RF0LA_0RA0RG_0LF---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 23548482). vm_cast_no_check (eq_refl (Some true)). Qed.
