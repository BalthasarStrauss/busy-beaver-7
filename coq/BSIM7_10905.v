(* BSIM7_10905.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10905) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=8263513691973 ops=45955624 p=5 *)
Lemma bsim_10905_00 : halts (TM_from_str "1RB0RD_1RC0LG_1LD1LC_1RE0LC_0RF1RE_1RA1RF_---1LB") c0.
Proof. apply (accel_halts _ 5 (N.to_nat 200000) 45955640). vm_cast_no_check (eq_refl (Some true)). Qed.
