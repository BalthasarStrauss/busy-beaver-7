(* BSIM7_2044.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2044) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35243248647283 ops=29358455 p=12 *)
Lemma bsim_2044_00 : halts (TM_from_str "1RB1RE_1LC0RG_1RA0LD_1LB0LD_0RF1LF_0LA0RA_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29358471). vm_cast_no_check (eq_refl (Some true)). Qed.
