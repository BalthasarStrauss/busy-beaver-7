(* BSIM7_3612.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3612) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=62397075980 ops=32041229 p=12 *)
Lemma bsim_3612_00 : halts (TM_from_str "1RB---_0LC0RD_1LE1LD_1LC1RB_1LF1LB_1RG1RF_1LA0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32041245). vm_cast_no_check (eq_refl (Some true)). Qed.
