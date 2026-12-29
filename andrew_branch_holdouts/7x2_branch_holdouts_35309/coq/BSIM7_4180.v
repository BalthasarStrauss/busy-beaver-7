(* BSIM7_4180.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4180) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=269795910332038 ops=47951333 p=12 *)
Lemma bsim_4180_00 : halts (TM_from_str "1RB0LA_0LC1RD_1LB1LA_0RE0RF_1LF0RA_1RG---_1LC0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 47951349). vm_cast_no_check (eq_refl (Some true)). Qed.
