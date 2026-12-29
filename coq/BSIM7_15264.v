(* BSIM7_15264.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15264) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=59849203213768 ops=26318876 p=12 *)
Lemma bsim_15264_00 : halts (TM_from_str "1RB0LE_1RC0RB_1RD0LF_1LA1RF_1LC0LA_1LG1RA_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26318892). vm_cast_no_check (eq_refl (Some true)). Qed.
