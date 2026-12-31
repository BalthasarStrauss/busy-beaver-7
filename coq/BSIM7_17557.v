(* BSIM7_17557.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17557) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=109951168608730 ops=23021348 p=9 *)
Lemma bsim_17557_00 : halts (TM_from_str "1RB1LE_0RC1RA_1LD0RA_1RE0LC_1RG1LF_---0LD_1LD0RE") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 23021364). vm_cast_no_check (eq_refl (Some true)). Qed.
