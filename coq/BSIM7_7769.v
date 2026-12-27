(* BSIM7_7769.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7769) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54952882189727 ops=30197349 p=6 *)
Lemma bsim_7769_00 : halts (TM_from_str "1RB0LD_1RC0RB_1RD0RE_1LA0LD_1RF0RE_0RB1RG_1RF---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 30197365). vm_cast_no_check (eq_refl (Some true)). Qed.
