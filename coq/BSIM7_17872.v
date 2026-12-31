(* BSIM7_17872.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17872) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12272843961592 ops=25041455 p=12 *)
Lemma bsim_17872_00 : halts (TM_from_str "1RB1LG_0LC1RA_1LF1RD_0RE0LD_1LB1LC_1LA1LC_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25041471). vm_cast_no_check (eq_refl (Some true)). Qed.
