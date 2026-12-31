(* BSIM7_16266.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16266) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15859976789033 ops=21095577 p=9 *)
Lemma bsim_16266_00 : halts (TM_from_str "1RB0LD_0RC1RE_0RD1RD_1LB0RC_0LA1LF_0LD1LG_1LE---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 21095593). vm_cast_no_check (eq_refl (Some true)). Qed.
