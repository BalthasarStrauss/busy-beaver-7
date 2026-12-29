(* BSIM7_12844.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12844) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=98707707616 ops=29464083 p=12 *)
Lemma bsim_12844_00 : halts (TM_from_str "1RB1RG_1LC1LG_1RD1LC_---0RE_0RC1LF_0LB1LF_1RA0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29464099). vm_cast_no_check (eq_refl (Some true)). Qed.
