(* BSIM7_18247.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18247) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33913902947949 ops=22307815 p=12 *)
Lemma bsim_18247_00 : halts (TM_from_str "1RB0LG_1LC0RE_0LA0LD_1RA1LF_0RF1RE_0LD1RC_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22307831). vm_cast_no_check (eq_refl (Some true)). Qed.
