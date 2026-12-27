(* BSIM7_8002.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8002) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=121166663880 ops=22268995 p=11 *)
Lemma bsim_8002_00 : halts (TM_from_str "1RB1RA_1LC0RA_---1RD_1LF0LE_1LG1LF_1RA1LD_0LF0LB") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 22269011). vm_cast_no_check (eq_refl (Some true)). Qed.
