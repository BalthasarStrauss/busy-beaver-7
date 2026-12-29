(* BSIM7_14144.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14144) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31633858791029 ops=21409881 p=7 *)
Lemma bsim_14144_00 : halts (TM_from_str "1RB0RA_1LC1RA_0LD1LC_1LE0LA_0LF0RA_1RA0LG_---1RB") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 21409897). vm_cast_no_check (eq_refl (Some true)). Qed.
