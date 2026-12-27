(* BSIM7_2190.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2190) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27304651056992 ops=30870780 p=7 *)
Lemma bsim_2190_00 : halts (TM_from_str "1RB0RC_1RC1RG_1LD0LC_1RE1LC_0RA1RF_0RE1RE_1RC---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 30870796). vm_cast_no_check (eq_refl (Some true)). Qed.
