(* BSIM7_3835.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3835) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=91625970170 ops=33030169 p=12 *)
Lemma bsim_3835_00 : halts (TM_from_str "1RB1RE_0RC---_1LD1RG_1LE0LF_1RC1RE_0RE0LD_1RC0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33030185). vm_cast_no_check (eq_refl (Some true)). Qed.
