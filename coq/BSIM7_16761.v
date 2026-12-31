(* BSIM7_16761.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16761) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=60289006560186 ops=22961772 p=10 *)
Lemma bsim_16761_00 : halts (TM_from_str "1RB1RE_1LC1RF_1LD0LC_1RA0RG_1LE0LB_1RD---_1RA1RE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 22961788). vm_cast_no_check (eq_refl (Some true)). Qed.
