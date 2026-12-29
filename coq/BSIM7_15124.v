(* BSIM7_15124.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15124) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=105553275676848 ops=22171158 p=10 *)
Lemma bsim_15124_00 : halts (TM_from_str "1RB0LA_0RC1RG_0LD1RE_1LA1LF_0RF---_0LA0RB_1LB1RD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 22171174). vm_cast_no_check (eq_refl (Some true)). Qed.
