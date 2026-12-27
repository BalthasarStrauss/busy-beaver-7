(* BSIM7_5003.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5003) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=24337309870327 ops=24701820 p=8 *)
Lemma bsim_5003_00 : halts (TM_from_str "1RB0RA_1LB0LC_1LD0RF_1LE1LF_1RA1LD_0RB1LG_1LC---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 24701836). vm_cast_no_check (eq_refl (Some true)). Qed.
