(* BSIM7_2095.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2095) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=21723683876 ops=8439608 p=12 *)
Lemma bsim_2095_00 : halts (TM_from_str "1RB1RG_0LC1RF_1LD0RD_1LE0LB_0RF1LC_---1RG_0RC0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 8439624). vm_cast_no_check (eq_refl (Some true)). Qed.
