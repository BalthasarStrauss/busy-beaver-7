(* BSIM7_17935.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17935) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=114996611019 ops=20592516 p=12 *)
Lemma bsim_17935_00 : halts (TM_from_str "1RB0LG_0LC1RA_0RA0LD_1LB0RE_0RF1RC_1RG---_0RD0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20592532). vm_cast_no_check (eq_refl (Some true)). Qed.
