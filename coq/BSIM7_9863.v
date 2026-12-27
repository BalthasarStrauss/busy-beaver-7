(* BSIM7_9863.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9863) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=80417703987 ops=43160919 p=12 *)
Lemma bsim_9863_00 : halts (TM_from_str "1RB0RG_0LC0RC_1RF1LD_0RE0LE_1LC1LE_---0RA_1RD1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43160935). vm_cast_no_check (eq_refl (Some true)). Qed.
