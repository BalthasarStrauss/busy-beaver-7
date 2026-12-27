(* BSIM7_10961.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10961) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=209034967727234 ops=46393765 p=12 *)
Lemma bsim_10961_00 : halts (TM_from_str "1RB1RB_1LC0LG_1RD1LB_1RA0RE_0RF1RE_0LC1RD_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46393781). vm_cast_no_check (eq_refl (Some true)). Qed.
