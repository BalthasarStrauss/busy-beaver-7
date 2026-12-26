(* BSIM7_1707.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1707) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23574096059547 ops=25310473 p=12 *)
Lemma bsim_1707_00 : halts (TM_from_str "1RB---_0RC1RF_1LD1LG_0LE0LD_1LF1LD_1RG0RD_0LG0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25310489). vm_cast_no_check (eq_refl (Some true)). Qed.
