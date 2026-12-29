(* BSIM7_1737.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1737) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=2747519922 ops=4621901 p=6 *)
Lemma bsim_1737_00 : ~ halts (TM_from_str "1RB1LA_1RC0RF_0RD0RG_1LE1RE_0LA0LE_0RE1LC_1RD---") c0.
Proof. apply (accel_nonhalts _ 6 (N.to_nat 200000) 4621917). vm_cast_no_check (eq_refl (Some false)). Qed.
