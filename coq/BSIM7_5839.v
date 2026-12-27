(* BSIM7_5839.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5839) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=68719478914 ops=34603102 p=10 *)
Lemma bsim_5839_00 : halts (TM_from_str "1RB1LA_1RC1LF_1LD1RG_1LF1LE_0RG0LD_1RA1RF_---1RC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 34603118). vm_cast_no_check (eq_refl (Some true)). Qed.
