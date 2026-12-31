(* BSIM7_17114.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17114) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=40362416299964 ops=23728342 p=10 *)
Lemma bsim_17114_00 : halts (TM_from_str "1RB0LC_1RC0RD_1LA0LC_1RE---_1RF0RF_1RG0RF_0RA1RD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 23728358). vm_cast_no_check (eq_refl (Some true)). Qed.
