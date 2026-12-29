(* BSIM7_14549.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14549) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=69115097670022 ops=25234100 p=7 *)
Lemma bsim_14549_00 : halts (TM_from_str "1RB1RG_0LC0RF_---1LD_1LE0RA_1LA1LB_1RD1LF_0RA0LE") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 25234116). vm_cast_no_check (eq_refl (Some true)). Qed.
