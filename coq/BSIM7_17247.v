(* BSIM7_17247.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17247) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=48794962996 ops=23227616 p=12 *)
Lemma bsim_17247_00 : halts (TM_from_str "1RB0LF_1LC0RD_1LA1RD_1RF1LE_0LD1RF_0RB0LG_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23227632). vm_cast_no_check (eq_refl (Some true)). Qed.
