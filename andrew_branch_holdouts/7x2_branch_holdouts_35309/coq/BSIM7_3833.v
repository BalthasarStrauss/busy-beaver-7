(* BSIM7_3833.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3833) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=91625970174 ops=33030169 p=12 *)
Lemma bsim_3833_00 : halts (TM_from_str "1RB1LB_0RC---_1LD1RG_1LE0LF_1RC1RE_0RG0LD_1RC0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33030185). vm_cast_no_check (eq_refl (Some true)). Qed.
