(* BSIM7_4386.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4386) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12402183441196 ops=20537844 p=8 *)
Lemma bsim_4386_00 : halts (TM_from_str "1RB1RD_0LC1RA_1LA1LD_1LE1LF_1LC0LG_0LG0RB_---1LC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 20537860). vm_cast_no_check (eq_refl (Some true)). Qed.
