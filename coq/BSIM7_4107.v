(* BSIM7_4107.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4107) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16650867317174 ops=32282006 p=12 *)
Lemma bsim_4107_00 : halts (TM_from_str "1RB1LF_0RC1RB_1LD0RA_1RD1LE_---0LF_1LA0LG_0RC0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32282022). vm_cast_no_check (eq_refl (Some true)). Qed.
