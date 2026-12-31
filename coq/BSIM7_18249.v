(* BSIM7_18249.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18249) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=175921986283705 ops=22311497 p=12 *)
Lemma bsim_18249_00 : halts (TM_from_str "1RB0RD_0RC1LE_1RD1LF_0LB1RA_1LB0LG_0RA0LC_0LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22311513). vm_cast_no_check (eq_refl (Some true)). Qed.
