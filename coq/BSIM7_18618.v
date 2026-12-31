(* BSIM7_18618.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18618) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=126680587392007 ops=23931838 p=9 *)
Lemma bsim_18618_00 : halts (TM_from_str "1RB0LA_0RC---_1RD0LE_1LA0RE_1LF1RC_1RG0LC_1RA0RF") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 23931854). vm_cast_no_check (eq_refl (Some true)). Qed.
