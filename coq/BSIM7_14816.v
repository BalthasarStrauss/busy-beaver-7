(* BSIM7_14816.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14816) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=123280505743 ops=26023727 p=10 *)
Lemma bsim_14816_00 : halts (TM_from_str "1RB1RA_1LC1RG_1RE0LD_1LB1RB_1LE0RF_---1RA_1LF0RE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 26023743). vm_cast_no_check (eq_refl (Some true)). Qed.
