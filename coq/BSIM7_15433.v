(* BSIM7_15433.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15433) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39002295536249 ops=26376426 p=12 *)
Lemma bsim_15433_00 : halts (TM_from_str "1RB0LF_0LC1RG_1LA1LD_0LE1LD_0RF---_1LC1RC_0RB0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26376442). vm_cast_no_check (eq_refl (Some true)). Qed.
