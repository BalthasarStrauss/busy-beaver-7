(* BSIM7_4371.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4371) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=338812549639197 ops=48138111 p=12 *)
Lemma bsim_4371_00 : halts (TM_from_str "1RB0LA_1LC1RD_---1LA_1RF0RE_1LB0RC_1RA0RG_1RB0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48138127). vm_cast_no_check (eq_refl (Some true)). Qed.
