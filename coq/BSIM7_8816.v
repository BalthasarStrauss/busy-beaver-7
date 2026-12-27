(* BSIM7_8816.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8816) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=141201312721 ops=40686056 p=12 *)
Lemma bsim_8816_00 : halts (TM_from_str "1RB1RF_1LC1LA_---1LD_0LE1RG_1LA1LB_1LG0RA_1RD0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40686072). vm_cast_no_check (eq_refl (Some true)). Qed.
