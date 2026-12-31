(* BSIM7_15754.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15754) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38631676110279 ops=20017893 p=12 *)
Lemma bsim_15754_00 : halts (TM_from_str "1RB---_1LC0LB_1RD0LB_1RF0RE_1RD1LB_0RG0RB_0LA1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20017909). vm_cast_no_check (eq_refl (Some true)). Qed.
