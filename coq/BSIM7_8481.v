(* BSIM7_8481.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8481) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=149671245254663 ops=40097032 p=10 *)
Lemma bsim_8481_00 : halts (TM_from_str "1RB0LD_1LC0RA_1RG1RD_1LA1RE_1LF1RF_1RC0LA_0LB---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 40097048). vm_cast_no_check (eq_refl (Some true)). Qed.
