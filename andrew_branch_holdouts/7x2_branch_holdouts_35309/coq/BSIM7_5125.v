(* BSIM7_5125.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5125) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=230112592913 ops=78019780 p=6 *)
Lemma bsim_5125_00 : halts (TM_from_str "1RB1LE_0LC0RB_0RA1LD_0LE1LG_1LA0LF_1LE1LB_0LC---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 78019796). vm_cast_no_check (eq_refl (Some true)). Qed.
