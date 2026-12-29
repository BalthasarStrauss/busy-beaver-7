(* BSIM7_14288.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14288) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7301652668318 ops=24826835 p=12 *)
Lemma bsim_14288_00 : halts (TM_from_str "1RB0RA_1RC0LG_1RD0LA_1LE1LA_0LB0RF_---1RG_1LB1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24826851). vm_cast_no_check (eq_refl (Some true)). Qed.
