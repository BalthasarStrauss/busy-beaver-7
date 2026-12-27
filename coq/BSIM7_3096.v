(* BSIM7_3096.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3096) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4434556171339 ops=37082697 p=12 *)
Lemma bsim_3096_00 : halts (TM_from_str "1RB---_1RC0RF_0LD0RE_0LE1LD_1RA1LC_0RG0LD_1RB1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37082713). vm_cast_no_check (eq_refl (Some true)). Qed.
