(* BSIM7_7930.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7930) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=178364074015412 ops=34218097 p=12 *)
Lemma bsim_7930_00 : halts (TM_from_str "1RB---_1RC1RG_1RD1LA_0RE0RD_1RF1RD_1LC0LB_0LF1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34218113). vm_cast_no_check (eq_refl (Some true)). Qed.
