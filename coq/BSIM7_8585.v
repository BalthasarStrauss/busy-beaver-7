(* BSIM7_8585.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8585) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=46990978380243 ops=29358455 p=12 *)
Lemma bsim_8585_00 : halts (TM_from_str "1RB1RF_1LC0RG_1RD0LC_0LE0RA_1RB1LB_0RD1LD_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29358471). vm_cast_no_check (eq_refl (Some true)). Qed.
