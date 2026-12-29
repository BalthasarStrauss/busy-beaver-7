(* BSIM7_14091.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14091) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=100514314895 ops=23614705 p=9 *)
Lemma bsim_14091_00 : halts (TM_from_str "1RB0RA_1LC0RA_1RB1LD_0LE---_0LF1LG_0LB0RA_1RF1LG") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 23614721). vm_cast_no_check (eq_refl (Some true)). Qed.
