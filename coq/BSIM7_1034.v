(* BSIM7_1034.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1034) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=199015791929 ops=81698449 p=10 *)
Lemma bsim_1034_00 : halts (TM_from_str "1RB1LD_0RC0RA_0RD0RC_1LE1LG_1LA0LF_0LE0LB_1LB---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 81698465). vm_cast_no_check (eq_refl (Some true)). Qed.
