(* BSIM7_6471.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6471) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=492102209843 ops=131588078 p=6 *)
Lemma bsim_6471_00 : halts (TM_from_str "1RB1LE_0LC0RB_0RA1LD_0LE1LG_1LA0LF_1LE1LB_1RF---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 131588094). vm_cast_no_check (eq_refl (Some true)). Qed.
