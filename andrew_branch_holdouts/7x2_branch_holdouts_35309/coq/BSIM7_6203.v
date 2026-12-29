(* BSIM7_6203.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6203) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=123346078313729 ops=99766567 p=12 *)
Lemma bsim_6203_00 : halts (TM_from_str "1RB---_1RC1RA_1RD0RG_1LE0LD_1RF0LD_0RC0LC_1RE0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 99766583). vm_cast_no_check (eq_refl (Some true)). Qed.
