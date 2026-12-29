(* BSIM7_14851.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14851) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=82033621865924 ops=21369718 p=10 *)
Lemma bsim_14851_00 : halts (TM_from_str "1RB0RB_1LB1RC_1RF1LD_1RE0LD_0RB1RG_1LE0RA_---1RE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 21369734). vm_cast_no_check (eq_refl (Some true)). Qed.
