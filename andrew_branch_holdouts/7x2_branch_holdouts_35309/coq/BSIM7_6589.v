(* BSIM7_6589.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6589) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2149276306103912 ops=128064620 p=12 *)
Lemma bsim_6589_00 : halts (TM_from_str "1RB1RD_1RC0LG_0LA0RC_1LE1LC_1LB0LF_0LD1LF_1LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 128064636). vm_cast_no_check (eq_refl (Some true)). Qed.
