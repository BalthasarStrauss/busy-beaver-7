(* BSIM7_1115.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1115) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31337058293210 ops=20502437 p=7 *)
Lemma bsim_1115_00 : halts (TM_from_str "1RB---_0RC1RF_1RD0RG_0RE1RC_1RF0RA_1LG1LF_0RD0LF") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 20502453). vm_cast_no_check (eq_refl (Some true)). Qed.
