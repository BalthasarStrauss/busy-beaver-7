(* BSIM7_11156.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11156) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=101037682699613 ops=43355621 p=12 *)
Lemma bsim_11156_00 : halts (TM_from_str "1RB1LE_0RC0RB_1RD1RB_0LA1LD_1RD0LF_0LG---_0LC0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43355637). vm_cast_no_check (eq_refl (Some true)). Qed.
