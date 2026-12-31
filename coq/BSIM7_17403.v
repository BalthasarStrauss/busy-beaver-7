(* BSIM7_17403.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17403) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39537020487 ops=22519062 p=10 *)
Lemma bsim_17403_00 : halts (TM_from_str "1RB0LC_1LA0RE_1LD---_1LE1LF_1RB0RA_1RF1LG_0LB1LD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 22519078). vm_cast_no_check (eq_refl (Some true)). Qed.
