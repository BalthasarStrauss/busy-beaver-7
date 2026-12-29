(* BSIM7_12815.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12815) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=91228938992 ops=25177425 p=6 *)
Lemma bsim_12815_00 : halts (TM_from_str "1RB1LF_1RC0RB_0RD0RG_1RE1RA_1LA---_0LA0RG_0LF1LG") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 25177441). vm_cast_no_check (eq_refl (Some true)). Qed.
