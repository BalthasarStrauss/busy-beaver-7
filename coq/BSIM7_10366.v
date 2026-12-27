(* BSIM7_10366.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10366) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=65096749029235 ops=44161000 p=12 *)
Lemma bsim_10366_00 : halts (TM_from_str "1RB0LC_1LC1RD_1LA0LC_0RE1RE_1RB0RF_1RE0RG_0RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44161016). vm_cast_no_check (eq_refl (Some true)). Qed.
