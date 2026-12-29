(* BSIM7_13205.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13205) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=72897234233 ops=31473999 p=12 *)
Lemma bsim_13205_00 : halts (TM_from_str "1RB1RD_1LC1LG_---0RA_1RE0RA_1LF1RG_1LG1LF_0LA0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31474015). vm_cast_no_check (eq_refl (Some true)). Qed.
