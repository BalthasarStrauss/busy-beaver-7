(* BSIM7_15708.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15708) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19992162601087 ops=27162092 p=12 *)
Lemma bsim_15708_00 : halts (TM_from_str "1RB---_1RC0LE_0RD0RG_0LE1RG_1LF0RE_1LB0LF_1LA0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27162108). vm_cast_no_check (eq_refl (Some true)). Qed.
