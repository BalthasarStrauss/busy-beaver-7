(* BSIM7_5631.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5631) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=95607068825660 ops=34342108 p=7 *)
Lemma bsim_5631_00 : halts (TM_from_str "1RB0LA_1LC0RF_0RD1LD_0LE1RA_0RA0RA_0RD0RG_0LB---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 34342124). vm_cast_no_check (eq_refl (Some true)). Qed.
