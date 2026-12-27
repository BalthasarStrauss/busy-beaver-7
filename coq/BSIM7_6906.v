(* BSIM7_6906.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6906) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=47329051896743 ops=34258110 p=10 *)
Lemma bsim_6906_00 : halts (TM_from_str "1RB1RA_1LC0RA_---1LD_1RB1LE_0LF1LG_1RE0LD_0LE0LB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 34258126). vm_cast_no_check (eq_refl (Some true)). Qed.
