(* BSIM7_12263.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12263) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19546866392671 ops=22329984 p=12 *)
Lemma bsim_12263_00 : halts (TM_from_str "1RB0LE_0RC1RF_1LD0RD_1RA1RG_1LA1LE_1RB0RA_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22330000). vm_cast_no_check (eq_refl (Some true)). Qed.
