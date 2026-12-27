(* BSIM7_4484.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4484) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33053011896844 ops=32421067 p=12 *)
Lemma bsim_4484_00 : halts (TM_from_str "1RB1RF_0RC0LC_1LD1RA_0LE0LD_0RA1LD_0RG---_0RB0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32421083). vm_cast_no_check (eq_refl (Some true)). Qed.
