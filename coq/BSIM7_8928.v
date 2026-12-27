(* BSIM7_8928.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8928) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=73910888804728 ops=41078458 p=10 *)
Lemma bsim_8928_00 : halts (TM_from_str "1RB1LG_0RC0RA_1LD1RF_1LE0LD_1RA0RF_1RE0LC_---1RF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 41078474). vm_cast_no_check (eq_refl (Some true)). Qed.
