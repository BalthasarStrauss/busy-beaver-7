(* BSIM7_15916.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15916) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=117350788905 ops=27692038 p=12 *)
Lemma bsim_15916_00 : halts (TM_from_str "1RB0RD_0RC1RA_1LD1LA_1LE1RF_1LA0LF_1LB1LG_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27692054). vm_cast_no_check (eq_refl (Some true)). Qed.
