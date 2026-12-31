(* BSIM7_18297.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18297) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39529980733 ops=22519062 p=10 *)
Lemma bsim_18297_00 : halts (TM_from_str "1RB0LC_1LA0RE_1LD---_1LE1LF_1RB0RA_1LD1LG_0LB0RD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 22519078). vm_cast_no_check (eq_refl (Some true)). Qed.
