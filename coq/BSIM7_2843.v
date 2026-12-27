(* BSIM7_2843.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2843) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38670498744586 ops=35697933 p=6 *)
Lemma bsim_2843_00 : halts (TM_from_str "1RB---_1LC0RD_0LE1LA_1RF0LC_1LD0LB_0RG1RC_1RE0RG") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 35697949). vm_cast_no_check (eq_refl (Some true)). Qed.
