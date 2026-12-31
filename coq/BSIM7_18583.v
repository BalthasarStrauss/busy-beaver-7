(* BSIM7_18583.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18583) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38928843758 ops=23653765 p=12 *)
Lemma bsim_18583_00 : halts (TM_from_str "1RB0RC_1LC1RF_1LG1LD_1LE---_0RB0LG_1LE1RA_0RB1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23653781). vm_cast_no_check (eq_refl (Some true)). Qed.
