(* BSIM7_5867.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5867) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39378118674 ops=36645013 p=8 *)
Lemma bsim_5867_00 : halts (TM_from_str "1RB0LE_1LC1LB_1RF0RD_1LA1RD_0LD1LB_---1RG_0LB0RC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 36645029). vm_cast_no_check (eq_refl (Some true)). Qed.
