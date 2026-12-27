(* BSIM7_7873.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7873) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=141308273150 ops=32917970 p=12 *)
Lemma bsim_7873_00 : halts (TM_from_str "1RB1LD_1LB1LC_1RD0LA_1LF1RE_1RG0RF_1RA1RC_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32917986). vm_cast_no_check (eq_refl (Some true)). Qed.
