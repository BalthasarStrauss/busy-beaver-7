(* BSIM7_14623.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14623) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33884155877 ops=25509311 p=12 *)
Lemma bsim_14623_00 : halts (TM_from_str "1RB0LG_0LC1RA_1LA1LD_0LC1LE_---1LF_0RA0LA_1RF0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25509327). vm_cast_no_check (eq_refl (Some true)). Qed.
