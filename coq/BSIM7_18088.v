(* BSIM7_18088.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18088) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7313854953657 ops=20517163 p=10 *)
Lemma bsim_18088_00 : halts (TM_from_str "1RB1LF_1RC0RB_0LD0RA_1LA1LE_1LD0LD_1LC0LG_1LA---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 20517179). vm_cast_no_check (eq_refl (Some true)). Qed.
