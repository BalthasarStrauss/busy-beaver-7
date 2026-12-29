(* BSIM7_14197.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14197) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61274642410053 ops=24434813 p=12 *)
Lemma bsim_14197_00 : halts (TM_from_str "1RB1LD_0RC0RC_1RD0LA_1RE0LD_1RF1RG_1LA0RG_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24434829). vm_cast_no_check (eq_refl (Some true)). Qed.
