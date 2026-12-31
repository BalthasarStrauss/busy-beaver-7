(* BSIM7_18818.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18818) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=47853097215641 ops=25036470 p=12 *)
Lemma bsim_18818_00 : halts (TM_from_str "1RB0LB_1LC1RF_0LD0LB_1LE1LD_1LF0LG_1LA0RF_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25036486). vm_cast_no_check (eq_refl (Some true)). Qed.
