(* BSIM7_17849.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17849) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=62245496023 ops=24938848 p=12 *)
Lemma bsim_17849_00 : halts (TM_from_str "1RB1LD_1LC1LG_0LD1LB_0LE1RF_1LF1LD_1RD0RA_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24938864). vm_cast_no_check (eq_refl (Some true)). Qed.
