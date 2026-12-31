(* BSIM7_17954.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17954) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=48783377862 ops=23227616 p=12 *)
Lemma bsim_17954_00 : halts (TM_from_str "1RB0LE_1LC0RD_1LA1RB_1RE1LF_0RB1LG_0LD1RB_---1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23227632). vm_cast_no_check (eq_refl (Some true)). Qed.
