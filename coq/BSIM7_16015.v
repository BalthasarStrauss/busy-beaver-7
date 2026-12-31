(* BSIM7_16015.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16015) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33914483776 ops=25544390 p=12 *)
Lemma bsim_16015_00 : halts (TM_from_str "1RB0LE_1LC1RA_1LA1LD_0LC0LG_1RF0RD_0RA0LA_---1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25544406). vm_cast_no_check (eq_refl (Some true)). Qed.
