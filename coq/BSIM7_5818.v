(* BSIM7_5818.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5818) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2416325547856 ops=32337421 p=4 *)
Lemma bsim_5818_00 : halts (TM_from_str "1RB1RA_1RC0RC_1RD0LG_0RE0RA_1RF1LG_0LG---_1LC1LD") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 32337437). vm_cast_no_check (eq_refl (Some true)). Qed.
