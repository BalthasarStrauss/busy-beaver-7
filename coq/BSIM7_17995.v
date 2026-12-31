(* BSIM7_17995.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17995) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=44565179756 ops=20048266 p=12 *)
Lemma bsim_17995_00 : ~ halts (TM_from_str "1RB0LE_1LC0RF_1RE1LD_1LB1RG_1LD1RB_---0RD_0RD1LA") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 20048282). vm_cast_no_check (eq_refl (Some false)). Qed.
