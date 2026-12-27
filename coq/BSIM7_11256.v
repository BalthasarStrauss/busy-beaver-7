(* BSIM7_11256.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11256) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=377929170907916 ops=46727734 p=12 *)
Lemma bsim_11256_00 : halts (TM_from_str "1RB0LF_0LC0RG_1LE0LD_0LE1RF_1RD1LB_1RG---_0RA0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46727750). vm_cast_no_check (eq_refl (Some true)). Qed.
