(* BSIM7_6475.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6475) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34226421120 ops=33830235 p=10 *)
Lemma bsim_6475_00 : halts (TM_from_str "1RB0RF_1LC1RB_1RA0LD_1LE1LD_1LB0LF_---0RG_0RB1RE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 33830251). vm_cast_no_check (eq_refl (Some true)). Qed.
