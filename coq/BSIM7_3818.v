(* BSIM7_3818.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3818) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=9735475748769 ops=25172760 p=12 *)
Lemma bsim_3818_00 : halts (TM_from_str "1RB1LG_1LC0RA_0LF0RD_1LB1LE_0RF0RB_1LA0LD_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25172776). vm_cast_no_check (eq_refl (Some true)). Qed.
