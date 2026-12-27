(* BSIM7_2844.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2844) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=140898164649459 ops=35704945 p=7 *)
Lemma bsim_2844_00 : halts (TM_from_str "1RB1RG_1LC0LD_1RE1LD_1RE0LB_0LE0RF_1RA1RE_---0RB") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 35704961). vm_cast_no_check (eq_refl (Some true)). Qed.
