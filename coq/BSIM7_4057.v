(* BSIM7_4057.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4057) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=55216916078376 ops=25428508 p=12 *)
Lemma bsim_4057_00 : halts (TM_from_str "1RB0RA_0RC0RA_0LD1LF_1LE0RG_1LA0LF_1LC1LG_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25428524). vm_cast_no_check (eq_refl (Some true)). Qed.
