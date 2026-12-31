(* BSIM7_16439.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16439) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35896857486 ops=21903977 p=12 *)
Lemma bsim_16439_00 : halts (TM_from_str "1RB1RD_0LC1RF_1LA0LD_1LE1LG_0LF1LC_1LB0RA_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21903993). vm_cast_no_check (eq_refl (Some true)). Qed.
