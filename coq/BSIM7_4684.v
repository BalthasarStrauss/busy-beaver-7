(* BSIM7_4684.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4684) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=71242040713647 ops=28246190 p=12 *)
Lemma bsim_4684_00 : halts (TM_from_str "1RB1RE_1LC1LG_1LE0LD_1LB0RB_1LF0RE_1RA0LA_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28246206). vm_cast_no_check (eq_refl (Some true)). Qed.
