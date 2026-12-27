(* BSIM7_3047.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3047) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51082282641170 ops=34905038 p=12 *)
Lemma bsim_3047_00 : halts (TM_from_str "1RB1RE_0RC0LC_1LD1RA_1LE0LD_0RF0RB_1RG1RB_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34905054). vm_cast_no_check (eq_refl (Some true)). Qed.
