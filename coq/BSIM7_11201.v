(* BSIM7_11201.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11201) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=145047016236 ops=46546609 p=12 *)
Lemma bsim_11201_00 : halts (TM_from_str "1RB0RC_0LA0RG_1RD0RD_1LD0LE_1RF1LE_0RD1RA_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46546625). vm_cast_no_check (eq_refl (Some true)). Qed.
