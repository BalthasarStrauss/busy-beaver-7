(* BSIM7_8975.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8975) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=131972635714329 ops=41262348 p=12 *)
Lemma bsim_8975_00 : halts (TM_from_str "1RB---_1LC1LF_1LD0LB_0RD0LE_1RA0RG_0RG0RE_1LB1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41262364). vm_cast_no_check (eq_refl (Some true)). Qed.
