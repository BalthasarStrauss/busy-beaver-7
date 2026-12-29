(* BSIM7_12483.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12483) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=101321583877934 ops=26803983 p=12 *)
Lemma bsim_12483_00 : halts (TM_from_str "1RB0RA_1LC0RA_1LF0RD_1RB1LE_0LB1LG_1LD0RA_0LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26803999). vm_cast_no_check (eq_refl (Some true)). Qed.
