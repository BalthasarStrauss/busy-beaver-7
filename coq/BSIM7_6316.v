(* BSIM7_6316.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6316) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34546466133383 ops=29582960 p=12 *)
Lemma bsim_6316_00 : halts (TM_from_str "1RB1RF_1LC0RC_1RE0LD_1LB0LG_---0RA_0RF0RA_0LG1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29582976). vm_cast_no_check (eq_refl (Some true)). Qed.
