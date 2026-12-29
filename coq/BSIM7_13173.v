(* BSIM7_13173.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13173) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=67915859794 ops=28018250 p=6 *)
Lemma bsim_13173_00 : halts (TM_from_str "1RB0LB_1LC0RF_1RG1LD_1LE0LG_1LF---_0RD0RA_0LB1RA") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 28018266). vm_cast_no_check (eq_refl (Some true)). Qed.
