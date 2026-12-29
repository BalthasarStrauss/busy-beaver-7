(* BSIM7_13674.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13674) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=108511891899819 ops=20469858 p=12 *)
Lemma bsim_13674_00 : halts (TM_from_str "1RB1RG_1LC1RC_1RF1LD_0RE0LD_0LB0LF_1RA0RF_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20469874). vm_cast_no_check (eq_refl (Some true)). Qed.
