(* BSIM7_6598.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6598) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11486294693 ops=131058930 p=12 *)
Lemma bsim_6598_00 : halts (TM_from_str "1RB1LF_1LC0RD_1LA1LD_1LE0RA_0LB0LG_1LA0LC_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 131058946). vm_cast_no_check (eq_refl (Some true)). Qed.
