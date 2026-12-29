(* BSIM7_6791.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6791) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1447169673099 ops=206807507 p=4 *)
Lemma bsim_6791_00 : halts (TM_from_str "1RB1RG_1RC1RE_0RD0LG_0RE1RD_1LF1RA_1LC---_1LD0LG") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 206807523). vm_cast_no_check (eq_refl (Some true)). Qed.
