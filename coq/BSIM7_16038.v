(* BSIM7_16038.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16038) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54975712470429 ops=27934978 p=12 *)
Lemma bsim_16038_00 : halts (TM_from_str "1RB1LF_0LC1RD_---1LA_1RE1LC_1LA1RG_0LA1LB_1RE0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27934994). vm_cast_no_check (eq_refl (Some true)). Qed.
