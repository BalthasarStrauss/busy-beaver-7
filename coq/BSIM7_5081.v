(* BSIM7_5081.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5081) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15859976789031 ops=21095577 p=9 *)
Lemma bsim_5081_00 : halts (TM_from_str "1RB0LD_0RC1LE_0RD1RD_1LB0RC_1RF---_0LA1LG_0LD1LF") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 21095593). vm_cast_no_check (eq_refl (Some true)). Qed.
