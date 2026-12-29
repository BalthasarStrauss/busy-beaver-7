(* BSIM7_14547.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14547) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=68337731423 ops=25233773 p=12 *)
Lemma bsim_14547_00 : halts (TM_from_str "1RB1RE_1RC0RE_1LD1LE_1LB1LD_1RA1LF_0RF1RG_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25233789). vm_cast_no_check (eq_refl (Some true)). Qed.
