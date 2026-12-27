(* BSIM7_10913.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10913) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=206800568878 ops=45989444 p=12 *)
Lemma bsim_10913_00 : halts (TM_from_str "1RB1LB_0LC0RF_1LA1LD_1RE0RA_1LB1RD_1RG1LE_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45989460). vm_cast_no_check (eq_refl (Some true)). Qed.
