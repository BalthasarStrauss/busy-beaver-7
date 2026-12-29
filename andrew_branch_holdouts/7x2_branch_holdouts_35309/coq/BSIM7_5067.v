(* BSIM7_5067.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5067) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=466698174896564 ops=71059116 p=12 *)
Lemma bsim_5067_00 : halts (TM_from_str "1RB0LA_0RC1RG_0LD1RE_1LA0RA_0RF0LF_0LG1RD_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 71059132). vm_cast_no_check (eq_refl (Some true)). Qed.
