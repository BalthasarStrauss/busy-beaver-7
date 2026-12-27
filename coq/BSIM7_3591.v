(* BSIM7_3591.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3591) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=108363727997 ops=37603777 p=12 *)
Lemma bsim_3591_00 : halts (TM_from_str "1RB1RG_1LC1RE_1LD1LB_1LA0RA_---1RF_1RE1LD_0RA0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37603793). vm_cast_no_check (eq_refl (Some true)). Qed.
