(* BSIM7_3412.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3412) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=484847475906 ops=39037062 p=6 *)
Lemma bsim_3412_00 : halts (TM_from_str "1RB0RA_0LC0RB_1LE0RD_1LB1LG_1LF0RF_1RA1LD_1LC---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 39037078). vm_cast_no_check (eq_refl (Some true)). Qed.
