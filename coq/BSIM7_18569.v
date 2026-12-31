(* BSIM7_18569.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18569) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51815889362 ops=23603164 p=12 *)
Lemma bsim_18569_00 : halts (TM_from_str "1RB0RE_1LC1LE_1LC0LD_1RA1LD_1LF0RC_1RF1RG_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23603180). vm_cast_no_check (eq_refl (Some true)). Qed.
