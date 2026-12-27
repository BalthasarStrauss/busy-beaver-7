(* BSIM7_8201.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8201) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=90714550438 ops=38364653 p=8 *)
Lemma bsim_8201_00 : halts (TM_from_str "1RB1RD_1RC0RB_1RD0RG_1RE1LD_1RF1LC_0LD---_1LA0LG") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 38364669). vm_cast_no_check (eq_refl (Some true)). Qed.
