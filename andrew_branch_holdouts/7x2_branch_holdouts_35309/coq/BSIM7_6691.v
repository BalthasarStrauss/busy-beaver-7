(* BSIM7_6691.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6691) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=654291279415 ops=181036070 p=6 *)
Lemma bsim_6691_00 : halts (TM_from_str "1RB0LA_1LC1RD_0RE1LA_1RA0RC_1LD0RF_1LD1RG_1RE---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 181036086). vm_cast_no_check (eq_refl (Some true)). Qed.
