(* BSIM7_2131.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2131) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=62550065663496 ops=30197539 p=12 *)
Lemma bsim_2131_00 : halts (TM_from_str "1RB0LD_1RC1RF_1LA0RB_1LE1LD_0LC0LC_1RG1RA_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30197555). vm_cast_no_check (eq_refl (Some true)). Qed.
