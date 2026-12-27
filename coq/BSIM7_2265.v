(* BSIM7_2265.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2265) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=79672569516776 ops=31709378 p=7 *)
Lemma bsim_2265_00 : halts (TM_from_str "1RB1LC_0RC1RG_0LD1RE_0RE0RG_1RF0LE_1LA0RB_1RF---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 31709394). vm_cast_no_check (eq_refl (Some true)). Qed.
