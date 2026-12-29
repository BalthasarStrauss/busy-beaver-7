(* BSIM7_11635.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11635) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12177577253788 ops=42858183 p=6 *)
Lemma bsim_11635_00 : halts (TM_from_str "1RB1RE_0RC0RG_1LD1RF_0LE0LF_0RA0LF_1RA0LE_0RD---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 42858199). vm_cast_no_check (eq_refl (Some true)). Qed.
