(* BSIM7_7911.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7911) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=59825227586088 ops=883506985 p=12 *)
Lemma bsim_7911_00 : halts (TM_from_str "1RB0RD_1LC0RF_1RA0LB_1RE1RG_0RC0RE_1LB0LE_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 883507001). vm_cast_no_check (eq_refl (Some true)). Qed.
