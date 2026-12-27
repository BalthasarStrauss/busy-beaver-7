(* BSIM7_3789.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3789) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=24352632729530 ops=22450021 p=12 *)
Lemma bsim_3789_00 : halts (TM_from_str "1RB0LC_1LC---_1RF0LD_1LE0LA_0LB0RA_1RB1RG_0RF1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22450037). vm_cast_no_check (eq_refl (Some true)). Qed.
