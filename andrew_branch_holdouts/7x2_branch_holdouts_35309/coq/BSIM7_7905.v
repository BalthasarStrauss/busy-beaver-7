(* BSIM7_7905.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7905) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42125452283428267 ops=849793842 p=12 *)
Lemma bsim_7905_00 : halts (TM_from_str "1RB0RD_1RC1RE_1LD0LC_1RB1LC_0RF0RC_1RA0RG_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 849793858). vm_cast_no_check (eq_refl (Some true)). Qed.
