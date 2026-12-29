(* BSIM7_12781.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12781) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18438424926 ops=21784150 p=12 *)
Lemma bsim_12781_00 : halts (TM_from_str "1RB1RE_1LC0RA_1LA0LD_1LC0LF_1LB0RE_0LE0LG_0LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21784166). vm_cast_no_check (eq_refl (Some true)). Qed.
