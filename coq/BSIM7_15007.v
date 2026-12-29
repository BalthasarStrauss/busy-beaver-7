(* BSIM7_15007.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15007) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=72266593221 ops=26166416 p=12 *)
Lemma bsim_15007_00 : halts (TM_from_str "1RB0LE_1RC1LC_1LD0RF_0RE0RB_0RB1LA_1RG1LF_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26166432). vm_cast_no_check (eq_refl (Some true)). Qed.
