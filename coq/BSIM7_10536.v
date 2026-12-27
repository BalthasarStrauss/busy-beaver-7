(* BSIM7_10536.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10536) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=48979984069 ops=20907991 p=12 *)
Lemma bsim_10536_00 : halts (TM_from_str "1RB1RA_0LC1LA_1RF1LD_0LE1RF_1LA1RB_1LG0RC_---1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20908007). vm_cast_no_check (eq_refl (Some true)). Qed.
