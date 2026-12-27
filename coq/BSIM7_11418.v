(* BSIM7_11418.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11418) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20170656606214 ops=47304930 p=12 *)
Lemma bsim_11418_00 : halts (TM_from_str "1RB---_1LC0RE_0RD0LC_1LB1LA_0RA1RF_1RB0RG_0LA0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 47304946). vm_cast_no_check (eq_refl (Some true)). Qed.
