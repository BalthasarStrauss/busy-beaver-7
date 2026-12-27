(* BSIM7_10767.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10767) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=24950875253356 ops=45170592 p=12 *)
Lemma bsim_10767_00 : halts (TM_from_str "1RB0LG_1RC0RG_1LD0RG_0RA0LE_0LD0LF_1LD0RE_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45170608). vm_cast_no_check (eq_refl (Some true)). Qed.
