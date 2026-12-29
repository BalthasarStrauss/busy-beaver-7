(* BSIM7_15174.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15174) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36162485038 ops=26192717 p=12 *)
Lemma bsim_15174_00 : halts (TM_from_str "1RB0LE_1LC1RA_---1LD_0RB0LA_1LF1LA_0RG1LE_0RD1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26192733). vm_cast_no_check (eq_refl (Some true)). Qed.
