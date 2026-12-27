(* BSIM7_8717.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8717) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=158720034031 ops=40480810 p=10 *)
Lemma bsim_8717_00 : halts (TM_from_str "1RB0LF_1LC1RE_1LE0RD_---0LB_1LA0RE_1LB1LG_1LB1LD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 40480826). vm_cast_no_check (eq_refl (Some true)). Qed.
