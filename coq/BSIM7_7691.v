(* BSIM7_7691.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7691) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37124581613067 ops=28022324 p=8 *)
Lemma bsim_7691_00 : halts (TM_from_str "1RB---_0RC1LF_0LD1RG_0RE1LE_1LF1RC_1LB0LF_1RA1RD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 28022340). vm_cast_no_check (eq_refl (Some true)). Qed.
