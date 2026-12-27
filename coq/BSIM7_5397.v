(* BSIM7_5397.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5397) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=75577310428080 ops=26519231 p=12 *)
Lemma bsim_5397_00 : halts (TM_from_str "1RB0LC_1LA0RA_1RD1LC_1RE1RF_1RB0RC_1RG1LA_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26519247). vm_cast_no_check (eq_refl (Some true)). Qed.
