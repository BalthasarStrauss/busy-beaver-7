(* BSIM7_4500.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4500) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=137438955813 ops=34603111 p=10 *)
Lemma bsim_4500_00 : halts (TM_from_str "1RB1RA_1RC1LB_1RD0RE_1LE0RG_0RD1LF_1LA0LE_---0LB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 34603127). vm_cast_no_check (eq_refl (Some true)). Qed.
