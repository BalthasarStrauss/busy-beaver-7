(* BSIM7_6205.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6205) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=85788110413173 ops=37665158 p=12 *)
Lemma bsim_6205_00 : halts (TM_from_str "1RB1LG_1RC1RA_1LD0RD_1LE0LE_1LF0RD_1LA0LC_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37665174). vm_cast_no_check (eq_refl (Some true)). Qed.
