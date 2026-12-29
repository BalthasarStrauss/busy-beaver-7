(* BSIM7_12002.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12002) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=41765141335723 ops=28612239 p=8 *)
Lemma bsim_12002_00 : halts (TM_from_str "1RB0RA_0LC1RA_0RF1LD_1LE1LC_1LB---_0LG1LF_1RA1LC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 28612255). vm_cast_no_check (eq_refl (Some true)). Qed.
