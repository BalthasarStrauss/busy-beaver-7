(* BSIM7_18348.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18348) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=5684151874498 ops=20907010 p=7 *)
Lemma bsim_18348_00 : halts (TM_from_str "1RB1LA_1RC1RF_0RD0RE_1LE0LA_0RB1RE_1LG1LD_---1LF") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 20907026). vm_cast_no_check (eq_refl (Some true)). Qed.
