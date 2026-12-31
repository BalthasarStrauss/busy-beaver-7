(* BSIM7_15989.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15989) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25629837724420 ops=23084827 p=12 *)
Lemma bsim_15989_00 : halts (TM_from_str "1RB0LC_1LA1RD_1LA0LC_1RE---_0LG0RF_0RG0RF_0LB0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23084843). vm_cast_no_check (eq_refl (Some true)). Qed.
