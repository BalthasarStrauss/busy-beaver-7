(* BSIM7_3761.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3761) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27283051052 ops=33851181 p=4 *)
Lemma bsim_3761_00 : halts (TM_from_str "1RB1LB_1LC0RG_0LD0LC_0LE1LF_1RF---_0RA0LB_0RF1RF") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 33851197). vm_cast_no_check (eq_refl (Some true)). Qed.
