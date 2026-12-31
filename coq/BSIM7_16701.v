(* BSIM7_16701.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16701) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=5736426343669 ops=22825691 p=12 *)
Lemma bsim_16701_00 : halts (TM_from_str "1RB0LF_0RC---_1RD1RA_1RE0RG_1LC1LD_0LA1LF_1RE0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22825707). vm_cast_no_check (eq_refl (Some true)). Qed.
