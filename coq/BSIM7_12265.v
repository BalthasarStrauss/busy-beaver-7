(* BSIM7_12265.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12265) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=142215886876895 ops=22525596 p=12 *)
Lemma bsim_12265_00 : halts (TM_from_str "1RB0LB_1LC0RF_1LD1LC_0LE1LA_0RA1LE_---1RG_1LC1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22525612). vm_cast_no_check (eq_refl (Some true)). Qed.
