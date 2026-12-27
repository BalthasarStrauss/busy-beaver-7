(* BSIM7_2536.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2536) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37934179750929 ops=21415870 p=10 *)
Lemma bsim_2536_00 : halts (TM_from_str "1RB0LF_0RC1RE_1LD1RG_1RB1RF_1RC---_0LB0LG_0RA1LA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 21415886). vm_cast_no_check (eq_refl (Some true)). Qed.
