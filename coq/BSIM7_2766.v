(* BSIM7_2766.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2766) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=75212239662825 ops=32651235 p=10 *)
Lemma bsim_2766_00 : halts (TM_from_str "1RB0LG_0RC1RA_1RD0LF_0RE1RG_1LF---_1LC1LF_0LF1RB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 32651251). vm_cast_no_check (eq_refl (Some true)). Qed.
