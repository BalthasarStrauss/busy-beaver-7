(* BSIM7_10117.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10117) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=66703356800801 ops=29422097 p=12 *)
Lemma bsim_10117_00 : halts (TM_from_str "1RB1LC_1RC1LF_1LD0LE_1RC1LD_0LB1LA_---1RG_0RE0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29422113). vm_cast_no_check (eq_refl (Some true)). Qed.
