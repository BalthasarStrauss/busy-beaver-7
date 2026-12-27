(* BSIM7_9348.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9348) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=351340265758 ops=41975570 p=12 *)
Lemma bsim_9348_00 : halts (TM_from_str "1RB1RC_1RC0LG_1LD0RA_1LB1LE_1RF1LD_1LA0LC_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41975586). vm_cast_no_check (eq_refl (Some true)). Qed.
