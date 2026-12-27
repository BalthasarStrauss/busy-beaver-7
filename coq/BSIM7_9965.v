(* BSIM7_9965.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9965) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=140737723238533 ops=43540894 p=12 *)
Lemma bsim_9965_00 : halts (TM_from_str "1RB0RC_1LC1LD_1RE0LD_1RA0LB_0RF1RC_0LA1RG_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43540910). vm_cast_no_check (eq_refl (Some true)). Qed.
