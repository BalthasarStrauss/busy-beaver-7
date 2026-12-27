(* BSIM7_6000.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6000) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18979653710636 ops=33115522 p=12 *)
Lemma bsim_6000_00 : halts (TM_from_str "1RB0RE_0RC1RE_0LD---_1LE0LG_1RA0RF_0RD1LC_1LD1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33115538). vm_cast_no_check (eq_refl (Some true)). Qed.
