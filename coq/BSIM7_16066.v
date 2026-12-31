(* BSIM7_16066.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16066) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=104964393765034 ops=22309536 p=12 *)
Lemma bsim_16066_00 : halts (TM_from_str "1RB1LF_1LC1LE_---1LD_1RD0LB_1LA0LF_1RG1RB_0RG0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22309552). vm_cast_no_check (eq_refl (Some true)). Qed.
