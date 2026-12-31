(* BSIM7_18593.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18593) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=32876280945103 ops=23742042 p=12 *)
Lemma bsim_18593_00 : halts (TM_from_str "1RB1RF_1LC1LE_1RD1LB_0RA1RD_1LF0RF_1RG0LC_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23742058). vm_cast_no_check (eq_refl (Some true)). Qed.
