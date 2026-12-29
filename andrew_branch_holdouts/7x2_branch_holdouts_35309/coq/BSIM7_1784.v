(* BSIM7_1784.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1784) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1711142097410 ops=5621707 p=12 *)
Lemma bsim_1784_00 : halts (TM_from_str "1RB1LD_0LC0RB_0RA1RD_0LE0LF_1LA0RF_1LC0LG_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 5621723). vm_cast_no_check (eq_refl (Some true)). Qed.
