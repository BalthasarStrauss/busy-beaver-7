(* BSIM7_2845.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2845) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=433030069108944 ops=35714863 p=9 *)
Lemma bsim_2845_00 : halts (TM_from_str "1RB0LB_1LC0RE_1LA0LD_0LB1LF_1RA1RA_1LG---_0RC1LC") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 35714879). vm_cast_no_check (eq_refl (Some true)). Qed.
