(* BSIM7_17105.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17105) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=90357276125903 ops=23658183 p=10 *)
Lemma bsim_17105_00 : halts (TM_from_str "1RB1RG_1LC1RD_0LG0LD_1RA1RE_0RF---_0RA0RB_0LF1LC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 23658199). vm_cast_no_check (eq_refl (Some true)). Qed.
