(* BSIM7_7392.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7392) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29168575571645 ops=21118699 p=12 *)
Lemma bsim_7392_00 : halts (TM_from_str "1RB---_1LC1RE_1LD0LC_1RE0LF_1RB1RF_1RG1RB_0RD0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21118715). vm_cast_no_check (eq_refl (Some true)). Qed.
