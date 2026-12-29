(* BSIM7_5066.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5066) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=600040449886040 ops=71059116 p=12 *)
Lemma bsim_5066_00 : halts (TM_from_str "1RB---_1LC0RE_0LB1RD_0RG1LE_1RF0LE_0RC1RA_0LA1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 71059132). vm_cast_no_check (eq_refl (Some true)). Qed.
