(* BSIM7_11343.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11343) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=129446581827414 ops=46963348 p=12 *)
Lemma bsim_11343_00 : halts (TM_from_str "1RB1LG_1LC0RB_0LE1LD_1RB0LF_0RA0LA_1LD1LE_1LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46963364). vm_cast_no_check (eq_refl (Some true)). Qed.
