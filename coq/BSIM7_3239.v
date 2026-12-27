(* BSIM7_3239.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3239) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=74425098999 ops=28309668 p=12 *)
Lemma bsim_3239_00 : halts (TM_from_str "1RB0RD_1LC1LG_0LD1LB_1RE0LF_0RA1LG_0RB1RE_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28309684). vm_cast_no_check (eq_refl (Some true)). Qed.
