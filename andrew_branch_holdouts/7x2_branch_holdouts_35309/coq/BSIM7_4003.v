(* BSIM7_4003.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4003) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=46040194435 ops=38220758 p=12 *)
Lemma bsim_4003_00 : halts (TM_from_str "1RB0LB_1RC1LB_1LD1RF_---0LE_0RD1LA_0RB0RG_1LA1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38220774). vm_cast_no_check (eq_refl (Some true)). Qed.
