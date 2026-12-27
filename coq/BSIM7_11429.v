(* BSIM7_11429.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11429) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=203566106200 ops=47337038 p=8 *)
Lemma bsim_11429_00 : halts (TM_from_str "1RB0LE_0RC0RB_1LD0LG_0RA1LD_1LF---_1RF0LC_1RD1LE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 47337054). vm_cast_no_check (eq_refl (Some true)). Qed.
