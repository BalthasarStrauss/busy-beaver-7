(* BSIM7_5139.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5139) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=170597212887 ops=26622201 p=8 *)
Lemma bsim_5139_00 : halts (TM_from_str "1RB0LF_0RC0LE_1LC0LD_0RA0LG_1LD1RD_1RB---_1LB1LA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 26622217). vm_cast_no_check (eq_refl (Some true)). Qed.
