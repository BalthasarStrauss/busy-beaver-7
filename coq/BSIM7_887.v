(* BSIM7_887.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 887) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35745028069796 ops=30774275 p=12 *)
Lemma bsim_887_00 : halts (TM_from_str "1RB1RA_0RC0RA_1RD1LD_0LE0RA_0LG1LF_1LE0LC_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30774291). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=9216106993324 ops=31447884 p=12 *)
Lemma bsim_887_01 : halts (TM_from_str "1RB0LE_1RC1RF_0LD0RD_1RE0RD_1LF0RB_0LA1RG_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31447900). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=139117622483 ops=31468495 p=12 *)
Lemma bsim_887_02 : halts (TM_from_str "1RB0RC_1RC1RG_1LD0LD_1LF0LE_1RA1RE_1LA0LA_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31468511). vm_cast_no_check (eq_refl (Some true)). Qed.
