(* BSIM7_1559.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1559) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=125358431915 ops=3009126 p=9 *)
Lemma bsim_1559_00 : halts (TM_from_str "1RB0RE_1LC0LF_0LD1LB_1LE0LG_1RA0RE_0RG1RF_0LB---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 3009142). vm_cast_no_check (eq_refl (Some true)). Qed.
