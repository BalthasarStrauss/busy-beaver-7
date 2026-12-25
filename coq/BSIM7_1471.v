(* BSIM7_1471.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1471) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=14082304970027 ops=23926764 p=12 *)
Lemma bsim_1471_00 : halts (TM_from_str "1RB1RC_0RC0RF_1LC0RD_1RF0LE_1LD0LD_1RA1LG_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23926780). vm_cast_no_check (eq_refl (Some true)). Qed.
