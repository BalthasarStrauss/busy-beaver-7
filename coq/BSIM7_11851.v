(* BSIM7_11851.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11851) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4241471960899 ops=29963270 p=8 *)
Lemma bsim_11851_00 : halts (TM_from_str "1RB1RC_1LA0RA_0RB1LD_1LD0LE_1LF0LG_0RF0LB_0RD---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 29963286). vm_cast_no_check (eq_refl (Some true)). Qed.
