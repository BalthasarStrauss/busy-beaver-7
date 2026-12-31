(* BSIM7_17373.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17373) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=86457901346760 ops=24336819 p=12 *)
Lemma bsim_17373_00 : halts (TM_from_str "1RB0LC_0RC1LB_1LD1RE_0LA0LD_1RF0RB_1RG---_0RA1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24336835). vm_cast_no_check (eq_refl (Some true)). Qed.
