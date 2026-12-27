(* BSIM7_8594.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8594) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=88043118388835 ops=29859160 p=12 *)
Lemma bsim_8594_00 : halts (TM_from_str "1RB0LD_1RC1RE_0RD---_1LA1LD_1RF1RG_1RG0LB_1LG0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29859176). vm_cast_no_check (eq_refl (Some true)). Qed.
