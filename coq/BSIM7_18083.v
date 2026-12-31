(* BSIM7_18083.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18083) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22146194091 ops=21404458 p=12 *)
Lemma bsim_18083_00 : halts (TM_from_str "1RB0RB_1LC1LF_1LD0LD_0RE0LE_1LB1RF_1RG0RA_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21404474). vm_cast_no_check (eq_refl (Some true)). Qed.
