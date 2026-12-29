(* BSIM7_14089.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14089) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=56944919562 ops=23604843 p=12 *)
Lemma bsim_14089_00 : halts (TM_from_str "1RB0LD_0RC1RB_1LD1LE_1LA1LF_1RD0RG_---1LC_0LB1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23604859). vm_cast_no_check (eq_refl (Some true)). Qed.
