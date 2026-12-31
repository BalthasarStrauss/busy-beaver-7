(* BSIM7_15891.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15891) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=163312951521622 ops=25935687 p=12 *)
Lemma bsim_15891_00 : halts (TM_from_str "1RB0LC_1LC0RE_1LD1LB_1LA0LE_0LF1RE_0LG0RG_1LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25935703). vm_cast_no_check (eq_refl (Some true)). Qed.
