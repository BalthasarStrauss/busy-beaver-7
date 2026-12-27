(* BSIM7_8039.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8039) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=177046704680442 ops=27839122 p=8 *)
Lemma bsim_8039_00 : halts (TM_from_str "1RB0RE_1LC0RA_1LA1LD_0LC0LA_1RB0LF_0LG---_0RC0LF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 27839138). vm_cast_no_check (eq_refl (Some true)). Qed.
