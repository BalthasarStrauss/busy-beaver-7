(* BSIM7_6543.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6543) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=108241914348 ops=27227558 p=12 *)
Lemma bsim_6543_00 : halts (TM_from_str "1RB0RF_0LC1RA_1LD1LC_1RD0RE_0RA1LF_1LA0RG_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27227574). vm_cast_no_check (eq_refl (Some true)). Qed.
