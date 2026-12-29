(* BSIM7_6206.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6206) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=790155599223 ops=100394121 p=12 *)
Lemma bsim_6206_00 : halts (TM_from_str "1RB1RG_1LC1RE_1RD0RD_1RF0LB_1LF---_0RA0LD_0RC0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 100394137). vm_cast_no_check (eq_refl (Some true)). Qed.
