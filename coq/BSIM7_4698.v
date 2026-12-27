(* BSIM7_4698.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4698) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33648339021 ops=30184845 p=3 *)
Lemma bsim_4698_00 : halts (TM_from_str "1RB0RA_1RC1RG_1LD0LA_0LF1LE_1LG1LC_1RB---_1RC0LE") c0.
Proof. apply (accel_halts _ 3 (N.to_nat 200000) 30184861). vm_cast_no_check (eq_refl (Some true)). Qed.
