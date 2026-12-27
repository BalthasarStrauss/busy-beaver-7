(* BSIM7_3828.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3828) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=108306435533 ops=26164529 p=12 *)
Lemma bsim_3828_00 : halts (TM_from_str "1RB0RE_1LC1RC_1LF1LD_1RA0LA_0RG0LF_1RD0LG_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26164545). vm_cast_no_check (eq_refl (Some true)). Qed.
