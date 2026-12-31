(* BSIM7_17842.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17842) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=145434242624339 ops=24929574 p=12 *)
Lemma bsim_17842_00 : halts (TM_from_str "1RB0RG_1LC1RB_1RF1LD_1RC0LE_0LC1RE_0RG---_1RA0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24929590). vm_cast_no_check (eq_refl (Some true)). Qed.
