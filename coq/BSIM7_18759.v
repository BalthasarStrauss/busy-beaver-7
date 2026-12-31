(* BSIM7_18759.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18759) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=73232949837318 ops=24807276 p=10 *)
Lemma bsim_18759_00 : halts (TM_from_str "1RB0LG_1RC0RA_1RD0RA_0RE---_0LF1RA_1LG0RE_0LA1LE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 24807292). vm_cast_no_check (eq_refl (Some true)). Qed.
