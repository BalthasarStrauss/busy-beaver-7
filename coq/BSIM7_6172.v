(* BSIM7_6172.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6172) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2416325534400 ops=32337421 p=4 *)
Lemma bsim_6172_00 : halts (TM_from_str "1RB1RA_1RC0RC_1RD0LG_0RE0RA_1RF1LG_0LE---_1LC1LD") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 32337437). vm_cast_no_check (eq_refl (Some true)). Qed.
