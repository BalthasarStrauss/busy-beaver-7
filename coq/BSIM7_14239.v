(* BSIM7_14239.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14239) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=32865776422887 ops=21765311 p=8 *)
Lemma bsim_14239_00 : halts (TM_from_str "1RB0RG_1LC0LD_1RD0LC_1LE0RE_1RA0RF_1LC1LB_---1RD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 21765327). vm_cast_no_check (eq_refl (Some true)). Qed.
