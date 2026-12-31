(* BSIM7_15848.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15848) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=142216094803681 ops=20760798 p=12 *)
Lemma bsim_15848_00 : halts (TM_from_str "1RB1RF_1LC1LB_0LG1LD_1RE0LF_---0RA_1LB1LE_0RD1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20760814). vm_cast_no_check (eq_refl (Some true)). Qed.
