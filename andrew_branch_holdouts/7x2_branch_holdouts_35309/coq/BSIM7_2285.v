(* BSIM7_2285.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2285) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15564338317 ops=12735566 p=6 *)
Lemma bsim_2285_00 : halts (TM_from_str "1RB1LE_0LC0RB_0RA1LD_0LE1LG_1LA0LF_1LE0LC_1LA---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 12735582). vm_cast_no_check (eq_refl (Some true)). Qed.
