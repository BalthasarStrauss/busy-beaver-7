(* BSIM7_2466.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2466) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=68630420411842 ops=34077971 p=12 *)
Lemma bsim_2466_00 : halts (TM_from_str "1RB---_1LC1RE_0LD0LC_1LA0RF_0RA1RG_1LB0LB_0RD1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34077987). vm_cast_no_check (eq_refl (Some true)). Qed.
