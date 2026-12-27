(* BSIM7_8120.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8120) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=144482984927408 ops=35899155 p=12 *)
Lemma bsim_8120_00 : halts (TM_from_str "1RB1RD_0RC0LD_1RD1RG_1RE1LE_1LF1RG_0LB0RD_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35899171). vm_cast_no_check (eq_refl (Some true)). Qed.
