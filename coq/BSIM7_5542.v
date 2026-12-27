(* BSIM7_5542.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5542) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=73190249787 ops=22416173 p=6 *)
Lemma bsim_5542_00 : halts (TM_from_str "1RB1RG_0RC0LE_1RD0RA_1LE1RB_1RF0LD_0RB1LB_1RC---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 22416189). vm_cast_no_check (eq_refl (Some true)). Qed.
