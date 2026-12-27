(* BSIM7_6359.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6359) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=84647296045058 ops=36761115 p=7 *)
Lemma bsim_6359_00 : halts (TM_from_str "1RB0LA_0RC1LA_1LD1RD_1RE0RF_1RG1LB_1RA1RB_---0RF") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 36761131). vm_cast_no_check (eq_refl (Some true)). Qed.
