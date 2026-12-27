(* BSIM7_10837.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10837) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=180503393742 ops=45551769 p=12 *)
Lemma bsim_10837_00 : halts (TM_from_str "1RB1LA_1RC0RG_0LD1RB_0LF1LE_---1LD_1LA1LB_0RA1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45551785). vm_cast_no_check (eq_refl (Some true)). Qed.
