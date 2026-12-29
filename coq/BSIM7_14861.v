(* BSIM7_14861.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14861) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=56091951577 ops=22706591 p=12 *)
Lemma bsim_14861_00 : halts (TM_from_str "1RB1RB_1RC1LD_1LD1LE_1RF0LC_1LC0RA_---1RG_1RF1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22706607). vm_cast_no_check (eq_refl (Some true)). Qed.
