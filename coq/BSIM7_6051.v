(* BSIM7_6051.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6051) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51785394890687 ops=37294350 p=12 *)
Lemma bsim_6051_00 : halts (TM_from_str "1RB0LF_1RC0RG_1RD0RA_1RE1RD_1LA0RC_---1LG_0LA0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37294366). vm_cast_no_check (eq_refl (Some true)). Qed.
