(* BSIM7_6590.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6590) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=103574339508600 ops=34342108 p=7 *)
Lemma bsim_6590_00 : halts (TM_from_str "1RB1LC_1LA0RF_0LD1RG_0RE0RA_1RB---_0RC1RE_0LF0LG") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 34342124). vm_cast_no_check (eq_refl (Some true)). Qed.
