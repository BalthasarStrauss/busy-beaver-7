(* BSIM7_3881.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3881) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23518369905 ops=34464133 p=8 *)
Lemma bsim_3881_00 : halts (TM_from_str "1RB0RE_0LC0RA_1LD1LB_1LA1LC_1LF0LC_1RG0RA_---0RF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 34464149). vm_cast_no_check (eq_refl (Some true)). Qed.
