(* BSIM7_5551.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5551) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34836609892584 ops=23311989 p=12 *)
Lemma bsim_5551_00 : halts (TM_from_str "1RB---_1LC0RG_0LD0LC_1LE1LC_0RF1LD_0RB1RF_1LD0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23312005). vm_cast_no_check (eq_refl (Some true)). Qed.
