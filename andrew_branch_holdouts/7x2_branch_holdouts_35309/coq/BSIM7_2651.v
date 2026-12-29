(* BSIM7_2651.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2651) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11929965687272 ops=18567374 p=12 *)
Lemma bsim_2651_00 : halts (TM_from_str "1RB1LD_0RC0RB_0LD1RB_1LE1LF_0LA1LE_0LD1LG_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 18567390). vm_cast_no_check (eq_refl (Some true)). Qed.
