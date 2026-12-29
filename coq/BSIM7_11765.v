(* BSIM7_11765.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11765) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17322832520824 ops=20378732 p=9 *)
Lemma bsim_11765_00 : halts (TM_from_str "1RB1LF_0LC1LD_0LE1LA_1LB0LD_0RF1LD_1RG---_0RA0RG") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 20378748). vm_cast_no_check (eq_refl (Some true)). Qed.
