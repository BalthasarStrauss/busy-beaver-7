(* BSIM7_2645.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2645) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=78235263546 ops=18432450 p=12 *)
Lemma bsim_2645_00 : halts (TM_from_str "1RB1LD_1LC0LC_1LE0RA_1RE---_0LF0RC_1LA1LG_0LB1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 18432466). vm_cast_no_check (eq_refl (Some true)). Qed.
