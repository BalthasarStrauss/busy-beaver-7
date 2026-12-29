(* BSIM7_14399.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14399) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=66225725817506 ops=25136825 p=12 *)
Lemma bsim_14399_00 : halts (TM_from_str "1RB1RF_1LC0RF_1LA1LD_0LE1LG_1LB0RF_1RC0RE_1LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25136841). vm_cast_no_check (eq_refl (Some true)). Qed.
