(* BSIM7_2625.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2625) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28007151146 ops=18289827 p=12 *)
Lemma bsim_2625_00 : halts (TM_from_str "1RB1LD_1RC0RA_1LA1RE_0LA0LB_1RG1LF_---1RA_0RF0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 18289843). vm_cast_no_check (eq_refl (Some true)). Qed.
