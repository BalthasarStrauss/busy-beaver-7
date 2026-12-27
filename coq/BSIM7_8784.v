(* BSIM7_8784.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8784) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=77808915317526 ops=40504006 p=7 *)
Lemma bsim_8784_00 : halts (TM_from_str "1RB0LC_1LA1RD_1LA0LC_0RE1RA_1RG0LF_0RC---_0RA1RE") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 40504022). vm_cast_no_check (eq_refl (Some true)). Qed.
