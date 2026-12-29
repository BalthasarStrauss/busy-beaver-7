(* BSIM7_13940.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13940) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33157037513 ops=23085950 p=12 *)
Lemma bsim_13940_00 : halts (TM_from_str "1RB1LF_1LC0RE_1LD1LC_1LA1RD_1RD1RB_---1LG_1LC0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23085966). vm_cast_no_check (eq_refl (Some true)). Qed.
