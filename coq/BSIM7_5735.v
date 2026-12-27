(* BSIM7_5735.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5735) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=58000056474 ops=22234116 p=12 *)
Lemma bsim_5735_00 : halts (TM_from_str "1RB0RG_1LC1RF_0RD1LB_---1RE_0RA1RE_1LF0LD_1LG0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22234132). vm_cast_no_check (eq_refl (Some true)). Qed.
