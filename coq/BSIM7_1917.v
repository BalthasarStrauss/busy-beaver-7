(* BSIM7_1917.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1917) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=70446033194769 ops=27730067 p=12 *)
Lemma bsim_1917_00 : halts (TM_from_str "1RB0RC_0RC1LA_1LD0RE_0LE0LF_1RA0RF_1LG1RG_0LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27730083). vm_cast_no_check (eq_refl (Some true)). Qed.
