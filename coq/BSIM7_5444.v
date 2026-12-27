(* BSIM7_5444.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5444) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30482521864147 ops=32591345 p=12 *)
Lemma bsim_5444_00 : halts (TM_from_str "1RB0RA_1LC0RA_0LE0LD_1LE0LF_1RB1LC_1LG---_1LE0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32591361). vm_cast_no_check (eq_refl (Some true)). Qed.
