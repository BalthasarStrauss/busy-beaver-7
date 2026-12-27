(* BSIM7_8700.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8700) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=150519156183878 ops=40421309 p=8 *)
Lemma bsim_8700_00 : halts (TM_from_str "1RB0RE_1LC1LG_0RC0LD_1RD1LE_1LF1RA_1LC0LB_---0LA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 40421325). vm_cast_no_check (eq_refl (Some true)). Qed.
