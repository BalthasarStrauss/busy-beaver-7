(* BSIM7_1071.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1071) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50284819893234 ops=20383526 p=12 *)
Lemma bsim_1071_00 : halts (TM_from_str "1RB0LE_1LC0RF_1RA0LD_1LC1LB_0RC1RE_1RE1RG_0RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20383542). vm_cast_no_check (eq_refl (Some true)). Qed.
