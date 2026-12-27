(* BSIM7_7381.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7381) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=84272295365 ops=20540002 p=10 *)
Lemma bsim_7381_00 : halts (TM_from_str "1RB---_1LC0RG_1RD1LB_0LE0RE_0LC1RF_0RA1RE_0RD0LD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 20540018). vm_cast_no_check (eq_refl (Some true)). Qed.
