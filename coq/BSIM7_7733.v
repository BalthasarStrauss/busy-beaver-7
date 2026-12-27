(* BSIM7_7733.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7733) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=46061906312616 ops=29273321 p=12 *)
Lemma bsim_7733_00 : halts (TM_from_str "1RB0LG_1LC1LE_0LC0LD_1LA1LC_1RA1RF_1LF0RE_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29273337). vm_cast_no_check (eq_refl (Some true)). Qed.
