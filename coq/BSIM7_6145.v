(* BSIM7_6145.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6145) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30181016015 ops=28341635 p=10 *)
Lemma bsim_6145_00 : halts (TM_from_str "1RB1LG_0RC---_0RD1LC_1RE0LE_1LF1RG_0RA0LC_1RD0RF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 28341651). vm_cast_no_check (eq_refl (Some true)). Qed.
