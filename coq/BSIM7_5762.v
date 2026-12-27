(* BSIM7_5762.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5762) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26473203972238 ops=25207830 p=12 *)
Lemma bsim_5762_00 : halts (TM_from_str "1RB---_1LC1RF_1LD0LB_0LE0LC_1LA0LC_0RB0RG_1RB0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25207846). vm_cast_no_check (eq_refl (Some true)). Qed.
