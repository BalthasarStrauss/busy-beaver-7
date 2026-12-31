(* BSIM7_17501.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17501) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=152469819343681 ops=24528104 p=12 *)
Lemma bsim_17501_00 : halts (TM_from_str "1RB0LF_0RC0LA_1LD---_0RE0RA_1LF1RF_1RG1LA_1RE1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24528120). vm_cast_no_check (eq_refl (Some true)). Qed.
