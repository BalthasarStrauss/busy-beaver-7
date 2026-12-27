(* BSIM7_7833.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7833) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=45812970754355 ops=31995221 p=10 *)
Lemma bsim_7833_00 : halts (TM_from_str "1RB0RE_1LC1RD_1RD0LC_1RE---_0RF1RB_1RA0LG_0LF1LA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 31995237). vm_cast_no_check (eq_refl (Some true)). Qed.
