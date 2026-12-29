(* BSIM7_4049.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4049) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=68324572235 ops=41907594 p=12 *)
Lemma bsim_4049_00 : halts (TM_from_str "1RB1RE_1LC1LD_1RA0LD_1LB1RF_0RF1RA_1LG0RD_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41907610). vm_cast_no_check (eq_refl (Some true)). Qed.
