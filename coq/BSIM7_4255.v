(* BSIM7_4255.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4255) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=90571051041257 ops=33607098 p=12 *)
Lemma bsim_4255_00 : halts (TM_from_str "1RB0RE_0RC0LC_1LD0RA_1LE0LF_1RA0LD_0LB0LG_0RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33607114). vm_cast_no_check (eq_refl (Some true)). Qed.
