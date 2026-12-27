(* BSIM7_7320.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7320) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=41871732671 ops=20034919 p=12 *)
Lemma bsim_7320_00 : halts (TM_from_str "1RB1LE_0RC1RE_1LD0LG_0LA0RG_0RF1LG_---0RD_1RA1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20034935). vm_cast_no_check (eq_refl (Some true)). Qed.
