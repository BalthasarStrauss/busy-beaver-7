(* BSIM7_6923.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6923) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=62856049275319 ops=38245560 p=12 *)
Lemma bsim_6923_00 : halts (TM_from_str "1RB---_1LC0RB_1LD1LA_1LE0RF_0LF0LD_1RG0LB_1RE0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38245576). vm_cast_no_check (eq_refl (Some true)). Qed.
