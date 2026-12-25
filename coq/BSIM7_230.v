(* BSIM7_230.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 230) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=420731828271764 ops=61537474 p=10 *)
Lemma bsim_230_00 : halts (TM_from_str "1RB0RF_1LC0RB_0RD0LD_1LE1RB_1LA0LE_1RA0LG_0LF---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 61537490). vm_cast_no_check (eq_refl (Some true)). Qed.
