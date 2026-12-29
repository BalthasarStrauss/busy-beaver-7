(* BSIM7_11740.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11740) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=52605591682 ops=25634460 p=12 *)
Lemma bsim_11740_00 : halts (TM_from_str "1RB0RF_0RC1RE_1RD0LE_0LE0LF_1RA1LC_1RG1LF_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25634476). vm_cast_no_check (eq_refl (Some true)). Qed.
