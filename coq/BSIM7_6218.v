(* BSIM7_6218.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6218) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=422212431513178 ops=37815310 p=12 *)
Lemma bsim_6218_00 : halts (TM_from_str "1RB1RE_0RC0RA_1LD1LF_0LE1LC_1RA0RB_0LC1LG_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37815326). vm_cast_no_check (eq_refl (Some true)). Qed.
