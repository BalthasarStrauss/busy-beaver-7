(* BSIM7_5860.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5860) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51539609908 ops=36491861 p=12 *)
Lemma bsim_5860_00 : halts (TM_from_str "1RB1RE_1LC1LD_1RA0LD_1LB0RF_---1RD_0LD1RG_1RC1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36491877). vm_cast_no_check (eq_refl (Some true)). Qed.
