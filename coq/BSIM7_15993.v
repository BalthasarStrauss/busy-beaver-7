(* BSIM7_15993.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15993) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42612830245570 ops=23559757 p=8 *)
Lemma bsim_15993_00 : halts (TM_from_str "1RB0RA_0RC0RA_1LD1RG_1LE0LF_1RC0LE_1LD0LA_---1LA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 23559773). vm_cast_no_check (eq_refl (Some true)). Qed.
