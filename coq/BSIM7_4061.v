(* BSIM7_4061.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4061) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=142147316914097 ops=25896153 p=8 *)
Lemma bsim_4061_00 : halts (TM_from_str "1RB0RF_1LC0RA_1RE1LD_1LB0LF_0RE1RA_0RG0LC_1RF---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 25896169). vm_cast_no_check (eq_refl (Some true)). Qed.
