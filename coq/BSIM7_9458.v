(* BSIM7_9458.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9458) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=91783425145 ops=42488410 p=12 *)
Lemma bsim_9458_00 : halts (TM_from_str "1RB1RE_0LC1LD_1LA1LB_---1LE_1LF0RA_0RG1RB_0LE1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42488426). vm_cast_no_check (eq_refl (Some true)). Qed.
