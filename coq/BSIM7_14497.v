(* BSIM7_14497.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14497) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=157186219031471 ops=20760798 p=12 *)
Lemma bsim_14497_00 : halts (TM_from_str "1RB1RE_1LC1LB_0LG1LD_1RA0LE_1LB1LF_---0RA_0RD1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20760814). vm_cast_no_check (eq_refl (Some true)). Qed.
