(* BSIM7_8638.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8638) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27105207173369 ops=36492015 p=4 *)
Lemma bsim_8638_00 : halts (TM_from_str "1RB1LD_1RC0RB_1LA0RG_0LC1LE_0LF---_1RC1LF_1LD1RB") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 36492031). vm_cast_no_check (eq_refl (Some true)). Qed.
