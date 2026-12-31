(* BSIM7_16576.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16576) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4414606141062 ops=22301901 p=12 *)
Lemma bsim_16576_00 : halts (TM_from_str "1RB1RA_1RC0LF_1LD0RA_1LB1LE_0LC1LD_0LG0LC_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22301917). vm_cast_no_check (eq_refl (Some true)). Qed.
