(* BSIM7_1541.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1541) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25630324547459 ops=21190248 p=12 *)
Lemma bsim_1541_00 : halts (TM_from_str "1RB0RB_0RC0LC_1LD---_0LE1LF_0LA1LF_1RG0LB_0RD0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21190264). vm_cast_no_check (eq_refl (Some true)). Qed.
