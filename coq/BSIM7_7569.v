(* BSIM7_7569.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7569) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=206929050477 ops=24802289 p=8 *)
Lemma bsim_7569_00 : halts (TM_from_str "1RB1RA_0RC0LD_1RD1RF_1LE1RG_1LB0LE_1RE1RC_0RA---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 24802305). vm_cast_no_check (eq_refl (Some true)). Qed.
