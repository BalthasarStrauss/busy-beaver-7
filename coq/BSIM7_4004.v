(* BSIM7_4004.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4004) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=40567153726837 ops=34260354 p=12 *)
Lemma bsim_4004_00 : halts (TM_from_str "1RB1LG_0LC0RD_1LE1LA_0RB1RD_1LF0LC_0RC0LC_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34260370). vm_cast_no_check (eq_refl (Some true)). Qed.
