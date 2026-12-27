(* BSIM7_3417.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3417) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=121200365350 ops=39076951 p=12 *)
Lemma bsim_3417_00 : halts (TM_from_str "1RB1RD_1LC1LB_1LD1RB_1RA0LE_1RF1LD_0RG1LE_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39076967). vm_cast_no_check (eq_refl (Some true)). Qed.
