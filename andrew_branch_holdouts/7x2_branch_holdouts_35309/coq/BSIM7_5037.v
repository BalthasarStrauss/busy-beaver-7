(* BSIM7_5037.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5037) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=329698496207775 ops=70668036 p=12 *)
Lemma bsim_5037_00 : halts (TM_from_str "1RB1LC_1LC0RF_1RD0LC_1RE1RG_0LA0LB_1RA1RC_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 70668052). vm_cast_no_check (eq_refl (Some true)). Qed.
