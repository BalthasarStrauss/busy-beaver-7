(* BSIM7_15208.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15208) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43774405710 ops=21118421 p=12 *)
Lemma bsim_15208_00 : halts (TM_from_str "1RB0LE_1LC1RC_1LF1LD_1LA1RD_1LG0LB_---0RA_1RF0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21118437). vm_cast_no_check (eq_refl (Some true)). Qed.
