(* BSIM7_1943.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1943) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=84019396842515 ops=28082804 p=12 *)
Lemma bsim_1943_00 : halts (TM_from_str "1RB0RA_1LC0RC_1RA1LD_0LE0RB_1LB0LF_1LG---_0RA0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28082820). vm_cast_no_check (eq_refl (Some true)). Qed.
