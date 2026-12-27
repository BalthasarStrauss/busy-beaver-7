(* BSIM7_3122.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3122) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=173156866114 ops=37580681 p=12 *)
Lemma bsim_3122_00 : halts (TM_from_str "1RB1RA_1LC1RG_0LD1LC_1LE1LG_1RF1RA_---0RE_0LA0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37580697). vm_cast_no_check (eq_refl (Some true)). Qed.
