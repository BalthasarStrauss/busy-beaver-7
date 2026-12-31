(* BSIM7_18253.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18253) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37417832942652 ops=22324617 p=10 *)
Lemma bsim_18253_00 : halts (TM_from_str "1RB1LD_1RC0LD_1LA0RF_0LE0LB_1RE1RC_1RA1RG_---1LB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 22324633). vm_cast_no_check (eq_refl (Some true)). Qed.
