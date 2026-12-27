(* BSIM7_2157.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2157) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=8016842940927 ops=30555142 p=8 *)
Lemma bsim_2157_00 : halts (TM_from_str "1RB0LA_1LC0RF_1RA0LD_1LE1LB_1RB1LG_1RB0RF_0LF---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 30555158). vm_cast_no_check (eq_refl (Some true)). Qed.
