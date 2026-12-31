(* BSIM7_16275.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16275) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=237692733666015 ops=20505244 p=12 *)
Lemma bsim_16275_00 : halts (TM_from_str "1RB0LF_1RC1RD_1LC0RD_0RA1LE_1LA1RA_0LG1LB_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20505260). vm_cast_no_check (eq_refl (Some true)). Qed.
