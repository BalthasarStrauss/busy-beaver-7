(* BSIM7_6728.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6728) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=71733759718 ops=29212998 p=6 *)
Lemma bsim_6728_00 : halts (TM_from_str "1RB0LC_1LA1RG_0RD0LA_1RE0RB_0LG1RF_0RD---_1RD1RA") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 29213014). vm_cast_no_check (eq_refl (Some true)). Qed.
