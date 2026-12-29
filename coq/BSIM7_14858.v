(* BSIM7_14858.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14858) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17481917808025 ops=22258979 p=7 *)
Lemma bsim_14858_00 : halts (TM_from_str "1RB0LC_1LC0RE_1RA1LD_0LC1RA_0RA1RF_0RD1RG_0LD---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 22258995). vm_cast_no_check (eq_refl (Some true)). Qed.
