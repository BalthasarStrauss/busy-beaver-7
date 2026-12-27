(* BSIM7_7314.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7314) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=94881411904062 ops=32356655 p=12 *)
Lemma bsim_7314_00 : halts (TM_from_str "1RB1RA_1LC0RC_1RF0LD_1RE1LG_1LF---_1RG0LF_0RA0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32356671). vm_cast_no_check (eq_refl (Some true)). Qed.
