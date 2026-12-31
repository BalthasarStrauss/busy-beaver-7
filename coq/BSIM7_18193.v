(* BSIM7_18193.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18193) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=80909739860130 ops=21871844 p=12 *)
Lemma bsim_18193_00 : halts (TM_from_str "1RB1LG_1LC0RA_0LF1LD_1RE1LE_0LB0RF_0LD0RE_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21871860). vm_cast_no_check (eq_refl (Some true)). Qed.
