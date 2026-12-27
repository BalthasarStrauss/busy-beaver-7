(* BSIM7_7051.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7051) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30218286211368 ops=35172450 p=12 *)
Lemma bsim_7051_00 : halts (TM_from_str "1RB1RE_0LC1LF_1RC1LD_1LB0RA_0RD1RA_1LG1LC_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35172466). vm_cast_no_check (eq_refl (Some true)). Qed.
