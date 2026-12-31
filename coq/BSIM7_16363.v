(* BSIM7_16363.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16363) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=14310202530702 ops=20537844 p=8 *)
Lemma bsim_16363_00 : halts (TM_from_str "1RB1RD_0LC1RA_1LA1LD_1LE1LF_1LC0RD_0LG0RB_---1LC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 20537860). vm_cast_no_check (eq_refl (Some true)). Qed.
