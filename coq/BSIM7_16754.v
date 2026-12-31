(* BSIM7_16754.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16754) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=101741504057 ops=22908083 p=12 *)
Lemma bsim_16754_00 : halts (TM_from_str "1RB1RF_0LC0RC_0LE0RD_1RE---_1LF0RG_1RA0LB_0LA1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22908099). vm_cast_no_check (eq_refl (Some true)). Qed.
