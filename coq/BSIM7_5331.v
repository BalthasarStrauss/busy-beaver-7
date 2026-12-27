(* BSIM7_5331.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5331) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27184179656269 ops=34408111 p=12 *)
Lemma bsim_5331_00 : halts (TM_from_str "1RB1RB_1LC1RB_---1LD_1LE0LF_1RB0LB_1LG1RG_0RA0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34408127). vm_cast_no_check (eq_refl (Some true)). Qed.
