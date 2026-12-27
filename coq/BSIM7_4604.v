(* BSIM7_4604.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4604) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=47660048055231 ops=31540781 p=12 *)
Lemma bsim_4604_00 : halts (TM_from_str "1RB---_1LC1RC_0RF0LD_0LE1LD_1LB1RB_0RA1RG_1RF0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31540797). vm_cast_no_check (eq_refl (Some true)). Qed.
