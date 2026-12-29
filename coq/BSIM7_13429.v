(* BSIM7_13429.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13429) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=104927232215304 ops=36365781 p=12 *)
Lemma bsim_13429_00 : halts (TM_from_str "1RB0LA_1LC0RG_1RF0LD_1RE1LD_0RA0RC_---1RE_0LG0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36365797). vm_cast_no_check (eq_refl (Some true)). Qed.
