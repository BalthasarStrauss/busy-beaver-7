(* BSIM7_9178.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9178) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=21340415500845 ops=34726998 p=12 *)
Lemma bsim_9178_00 : halts (TM_from_str "1RB1RG_1LC0RA_0LD0LB_0LE0LD_1RF1LB_1RB---_1LA1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34727014). vm_cast_no_check (eq_refl (Some true)). Qed.
