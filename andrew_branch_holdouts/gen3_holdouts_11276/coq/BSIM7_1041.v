(* BSIM7_1041.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1041) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=232874973176264 ops=73323272 p=12 *)
Lemma bsim_1041_00 : halts (TM_from_str "1RB0LD_1RC1RB_1LA0RE_0LA1LD_1RF0RG_1RF0RA_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 73323288). vm_cast_no_check (eq_refl (Some true)). Qed.
