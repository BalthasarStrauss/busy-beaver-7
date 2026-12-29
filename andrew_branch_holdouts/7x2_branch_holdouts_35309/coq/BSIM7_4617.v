(* BSIM7_4617.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4617) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=59813076975 ops=54157994 p=12 *)
Lemma bsim_4617_00 : halts (TM_from_str "1RB0LC_1LA0RE_1LD1RC_1LE0LG_1RF1LA_---0RC_0RD1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 54158010). vm_cast_no_check (eq_refl (Some true)). Qed.
