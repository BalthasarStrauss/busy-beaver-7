(* BSIM7_4663.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4663) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13933457977744 ops=24720518 p=10 *)
Lemma bsim_4663_00 : halts (TM_from_str "1RB---_1RC0LG_1LD1RG_0RB0LE_1LD1LF_0RB1RD_1RF0RA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 24720534). vm_cast_no_check (eq_refl (Some true)). Qed.
