(* BSIM7_3567.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3567) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=6984106460189 ops=33932928 p=12 *)
Lemma bsim_3567_00 : halts (TM_from_str "1RB1LA_0RC0LD_1RD0RE_0LD1LE_0LA0RF_0RD1RG_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33932944). vm_cast_no_check (eq_refl (Some true)). Qed.
