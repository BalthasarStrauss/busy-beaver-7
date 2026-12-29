(* BSIM7_6405.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6405) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63048529043 ops=120002342 p=4 *)
Lemma bsim_6405_00 : halts (TM_from_str "1RB1LG_0RC0RB_1RD0RA_0LE---_1RG0RF_1LD1LA_0LA0LF") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 120002358). vm_cast_no_check (eq_refl (Some true)). Qed.
