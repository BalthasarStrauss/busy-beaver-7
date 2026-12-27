(* BSIM7_8412.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8412) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18486287439915 ops=39632993 p=12 *)
Lemma bsim_8412_00 : halts (TM_from_str "1RB0RE_1LC0LB_1RD0LB_0RA0LA_1RC1RF_0RF1RG_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39633009). vm_cast_no_check (eq_refl (Some true)). Qed.
