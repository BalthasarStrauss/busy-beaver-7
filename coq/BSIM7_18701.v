(* BSIM7_18701.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18701) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=270529270241 ops=24301270 p=4 *)
Lemma bsim_18701_00 : halts (TM_from_str "1RB0LF_0RC0RG_0RD0RG_1RE---_1RF0RA_1LA1LF_1RE0RA") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 24301286). vm_cast_no_check (eq_refl (Some true)). Qed.
