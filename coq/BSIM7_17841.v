(* BSIM7_17841.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17841) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=109075711510509 ops=24929574 p=12 *)
Lemma bsim_17841_00 : halts (TM_from_str "1RB0RG_1LC1RB_0RF1LD_1RC0LE_0LC1LD_1LG---_1RA0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24929590). vm_cast_no_check (eq_refl (Some true)). Qed.
