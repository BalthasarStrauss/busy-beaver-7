(* BSIM7_4439.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4439) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=53700561943216 ops=26144501 p=7 *)
Lemma bsim_4439_00 : halts (TM_from_str "1RB0RC_0RC1RG_0RD1RA_1LD1LE_1LF1RF_1RC0LD_---1RC") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 26144517). vm_cast_no_check (eq_refl (Some true)). Qed.
