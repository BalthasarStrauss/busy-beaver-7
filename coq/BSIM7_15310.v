(* BSIM7_15310.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15310) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33311292063724 ops=22352835 p=12 *)
Lemma bsim_15310_00 : halts (TM_from_str "1RB1LG_0RC1RB_1RD0RG_1LD1RE_---1RF_1RG1RC_1LA0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22352851). vm_cast_no_check (eq_refl (Some true)). Qed.
