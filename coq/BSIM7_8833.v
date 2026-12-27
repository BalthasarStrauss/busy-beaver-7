(* BSIM7_8833.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8833) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=234931996723707 ops=40720929 p=12 *)
Lemma bsim_8833_00 : halts (TM_from_str "1RB0RE_1LC0RD_0LD0LC_1LE0RF_1RA1RF_0LA1RG_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40720945). vm_cast_no_check (eq_refl (Some true)). Qed.
