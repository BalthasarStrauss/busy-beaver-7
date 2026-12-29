(* BSIM7_15508.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15508) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51102291192 ops=26605946 p=6 *)
Lemma bsim_15508_00 : halts (TM_from_str "1RB---_1LC0RC_1RE0LD_0LB0LF_0RB1RB_0RC1LG_0LG1RA") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 26605962). vm_cast_no_check (eq_refl (Some true)). Qed.
