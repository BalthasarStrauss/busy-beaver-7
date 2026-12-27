(* BSIM7_7349.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7349) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38821314797975 ops=20138879 p=12 *)
Lemma bsim_7349_00 : halts (TM_from_str "1RB0RE_0RC0RG_1LD1RA_0LE---_1RA0LF_1LE1RD_0RF1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20138895). vm_cast_no_check (eq_refl (Some true)). Qed.
