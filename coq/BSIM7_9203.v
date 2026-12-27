(* BSIM7_9203.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9203) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=330197223867620 ops=38727784 p=8 *)
Lemma bsim_9203_00 : halts (TM_from_str "1RB1LE_0RC0RB_1RD1LC_1LE0RF_1LA0LD_1RB0LG_0LF---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 38727800). vm_cast_no_check (eq_refl (Some true)). Qed.
