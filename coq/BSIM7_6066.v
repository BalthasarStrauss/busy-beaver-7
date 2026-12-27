(* BSIM7_6066.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6066) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=138514876292526 ops=37442437 p=12 *)
Lemma bsim_6066_00 : halts (TM_from_str "1RB0LB_1LC0RE_1LD0LD_1LA0LG_1LD1RF_0RE1LB_0LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37442453). vm_cast_no_check (eq_refl (Some true)). Qed.
