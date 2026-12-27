(* BSIM7_2042.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2042) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31271046952941 ops=29333707 p=8 *)
Lemma bsim_2042_00 : halts (TM_from_str "1RB0LD_0RC1LE_1RD1RF_1LB0RD_0LA1LG_1RC0LB_---1RF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 29333723). vm_cast_no_check (eq_refl (Some true)). Qed.
