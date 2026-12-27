(* BSIM7_6078.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6078) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=53431690364078 ops=20274717 p=12 *)
Lemma bsim_6078_00 : halts (TM_from_str "1RB0RG_1LB1RC_1LA1RD_1RE0LD_1LF0RF_1LA1LD_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20274733). vm_cast_no_check (eq_refl (Some true)). Qed.
