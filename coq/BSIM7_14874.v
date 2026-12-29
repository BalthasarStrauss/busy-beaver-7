(* BSIM7_14874.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14874) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=83881580584313 ops=23548466 p=9 *)
Lemma bsim_14874_00 : halts (TM_from_str "1RB0RE_1LC0RF_1LD0LC_0LE0RE_1RF0LA_0RA0RG_1RB---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 23548482). vm_cast_no_check (eq_refl (Some true)). Qed.
