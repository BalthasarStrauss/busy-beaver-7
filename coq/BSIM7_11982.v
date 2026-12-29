(* BSIM7_11982.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11982) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54182205059 ops=26166416 p=12 *)
Lemma bsim_11982_00 : halts (TM_from_str "1RB1LB_0RC1RG_1LD1RD_1LE0RE_0RF1LE_---1LA_1RB0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26166432). vm_cast_no_check (eq_refl (Some true)). Qed.
