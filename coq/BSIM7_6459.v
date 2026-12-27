(* BSIM7_6459.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6459) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18294516288534 ops=30953045 p=12 *)
Lemma bsim_6459_00 : halts (TM_from_str "1RB1RA_1LB1RC_0RG1RD_1LE1LF_1LC1LD_1LD0LD_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30953061). vm_cast_no_check (eq_refl (Some true)). Qed.
