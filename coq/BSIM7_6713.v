(* BSIM7_6713.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6713) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=82517597896800 ops=27405849 p=12 *)
Lemma bsim_6713_00 : halts (TM_from_str "1RB1LG_1RC0RA_0RD1RA_1RE1RG_1LF0LE_1RB0LE_0RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27405865). vm_cast_no_check (eq_refl (Some true)). Qed.
