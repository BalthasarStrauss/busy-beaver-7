(* BSIM7_3365.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3365) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=74583246579158 ops=29877760 p=12 *)
Lemma bsim_3365_00 : halts (TM_from_str "1RB1RE_1RC1LE_1LD0RA_0LC1RB_1RF0LE_0RD0RG_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29877776). vm_cast_no_check (eq_refl (Some true)). Qed.
