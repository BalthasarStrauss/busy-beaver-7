(* BSIM7_4366.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4366) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=83746935125 ops=48030997 p=12 *)
Lemma bsim_4366_00 : halts (TM_from_str "1RB1LG_1RC1RA_1LD1RG_---0LE_1RD1LF_1LA1LF_0RB0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48031013). vm_cast_no_check (eq_refl (Some true)). Qed.
