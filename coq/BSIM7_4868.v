(* BSIM7_4868.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4868) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34119755303326 ops=20898903 p=12 *)
Lemma bsim_4868_00 : halts (TM_from_str "1RB1LF_1LC0RB_1LD1LA_0RE0LD_0LF1RE_1LC0LG_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20898919). vm_cast_no_check (eq_refl (Some true)). Qed.
