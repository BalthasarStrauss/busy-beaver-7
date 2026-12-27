(* BSIM7_11356.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11356) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=179252555656 ops=47007534 p=12 *)
Lemma bsim_11356_00 : halts (TM_from_str "1RB0LB_1LC1RB_---1LD_1LE0RF_1LA1RA_0LG1RD_1LG0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 47007550). vm_cast_no_check (eq_refl (Some true)). Qed.
