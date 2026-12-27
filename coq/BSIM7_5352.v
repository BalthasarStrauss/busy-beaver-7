(* BSIM7_5352.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5352) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=104489553281 ops=21063320 p=10 *)
Lemma bsim_5352_00 : halts (TM_from_str "1RB1LD_0LC1RE_---1LD_1LA0LF_0RA0RD_0RG0LB_1LF1RE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 21063336). vm_cast_no_check (eq_refl (Some true)). Qed.
