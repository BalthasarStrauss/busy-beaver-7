(* BSIM7_13511.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13511) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27912053754472 ops=23811279 p=10 *)
Lemma bsim_13511_00 : halts (TM_from_str "1RB1RG_1LC1RF_1LD0LC_1RE0RE_0RA0LB_0RD---_1LG0RC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 23811295). vm_cast_no_check (eq_refl (Some true)). Qed.
