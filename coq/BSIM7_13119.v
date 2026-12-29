(* BSIM7_13119.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13119) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=77301487655029 ops=21351620 p=12 *)
Lemma bsim_13119_00 : halts (TM_from_str "1RB0LA_0RC1RG_1LD1RF_1LE1RA_0RC1LD_1RA1LA_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21351636). vm_cast_no_check (eq_refl (Some true)). Qed.
