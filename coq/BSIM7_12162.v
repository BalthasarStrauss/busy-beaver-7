(* BSIM7_12162.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12162) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63149281930 ops=31001904 p=12 *)
Lemma bsim_12162_00 : halts (TM_from_str "1RB1RC_0LC1RA_0RA1LD_1LE0LF_0RE1LB_1LG1LB_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31001920). vm_cast_no_check (eq_refl (Some true)). Qed.
