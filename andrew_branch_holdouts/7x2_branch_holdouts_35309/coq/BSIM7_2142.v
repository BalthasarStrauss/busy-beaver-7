(* BSIM7_2142.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2142) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=5883915771449 ops=9324448 p=12 *)
Lemma bsim_2142_00 : halts (TM_from_str "1RB---_0RC1RF_1RD0LC_0LE0RE_1RF1LC_1LC0RG_1LC0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 9324464). vm_cast_no_check (eq_refl (Some true)). Qed.
