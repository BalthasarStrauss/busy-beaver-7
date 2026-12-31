(* BSIM7_17585.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17585) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7301664132409 ops=24826835 p=12 *)
Lemma bsim_17585_00 : halts (TM_from_str "1RB0RA_1RC0LE_0RD0LA_1RE0RG_1LB1RF_0LB---_1LB0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24826851). vm_cast_no_check (eq_refl (Some true)). Qed.
