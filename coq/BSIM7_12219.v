(* BSIM7_12219.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12219) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=169074769529346 ops=38872976 p=12 *)
Lemma bsim_12219_00 : halts (TM_from_str "1RB0RA_1LC0RA_0LG0LD_1LE1RF_1RE1LD_---1LG_0LE0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38872992). vm_cast_no_check (eq_refl (Some true)). Qed.
