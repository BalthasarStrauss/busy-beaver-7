(* BSIM7_7313.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7313) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51796042756116 ops=32293359 p=10 *)
Lemma bsim_7313_00 : halts (TM_from_str "1RB1RA_1LC0RA_---1LD_1LE0LE_1RB1LF_0LG1LB_1LD0RF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 32293375). vm_cast_no_check (eq_refl (Some true)). Qed.
