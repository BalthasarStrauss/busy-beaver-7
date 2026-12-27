(* BSIM7_4103.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4103) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43268070553 ops=31880090 p=8 *)
Lemma bsim_4103_00 : halts (TM_from_str "1RB1RD_1LC1LB_1RA1LD_1RE0LF_0RC1RF_0LG0RC_---0LB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 31880106). vm_cast_no_check (eq_refl (Some true)). Qed.
