(* BSIM7_7024.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7024) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=55586361991646 ops=32465851 p=12 *)
Lemma bsim_7024_00 : halts (TM_from_str "1RB1LG_0RC0RB_0LD1LA_0LE---_1RG0RF_0RG1LG_1LE0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32465867). vm_cast_no_check (eq_refl (Some true)). Qed.
