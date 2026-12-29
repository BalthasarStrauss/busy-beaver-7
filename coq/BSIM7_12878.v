(* BSIM7_12878.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12878) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=49014379736529 ops=33837270 p=12 *)
Lemma bsim_12878_00 : halts (TM_from_str "1RB0LD_1RC0RE_0RD1RB_1LA0LD_1RF0RB_1LA0RG_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33837286). vm_cast_no_check (eq_refl (Some true)). Qed.
