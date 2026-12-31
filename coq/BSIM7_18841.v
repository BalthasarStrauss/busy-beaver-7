(* BSIM7_18841.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18841) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=81083196388538 ops=25117993 p=7 *)
Lemma bsim_18841_00 : halts (TM_from_str "1RB1RC_0RC1RF_1RD0RG_1LE0RB_---1LF_0LG0LE_1RA0LG") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 25118009). vm_cast_no_check (eq_refl (Some true)). Qed.
