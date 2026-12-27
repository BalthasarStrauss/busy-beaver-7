(* BSIM7_5462.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5462) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20360028243980 ops=34599299 p=12 *)
Lemma bsim_5462_00 : halts (TM_from_str "1RB1RE_0RC0RA_0LD0LF_1LA1LD_0RG1LF_1LC0LA_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34599315). vm_cast_no_check (eq_refl (Some true)). Qed.
