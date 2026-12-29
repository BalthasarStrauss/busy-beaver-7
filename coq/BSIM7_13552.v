(* BSIM7_13552.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13552) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=82463667439963 ops=27852957 p=12 *)
Lemma bsim_13552_00 : halts (TM_from_str "1RB0RF_1RC0RE_1LD0RA_1LA0LE_1RA0LC_0RG1RD_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27852973). vm_cast_no_check (eq_refl (Some true)). Qed.
