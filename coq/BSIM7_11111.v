(* BSIM7_11111.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11111) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=697793990321 ops=34258888 p=12 *)
Lemma bsim_11111_00 : halts (TM_from_str "1RB---_1RC0RE_1RD1RE_1LE1LE_0RG0LF_1LE1LC_1RB1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34258904). vm_cast_no_check (eq_refl (Some true)). Qed.
