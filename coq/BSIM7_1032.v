(* BSIM7_1032.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1032) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=248895062336 ops=78272880 p=12 *)
Lemma bsim_1032_00 : halts (TM_from_str "1RB1LD_1RC0RA_1LA1RE_0LA0LB_0LF0RF_---0LG_1LA1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 78272896). vm_cast_no_check (eq_refl (Some true)). Qed.
