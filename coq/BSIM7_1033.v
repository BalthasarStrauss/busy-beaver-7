(* BSIM7_1033.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1033) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=248856686472 ops=78272880 p=12 *)
Lemma bsim_1033_00 : halts (TM_from_str "1RB1LE_1RC0RA_0LD0RF_1LA1RD_0LA0LB_0LA1RG_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 78272896). vm_cast_no_check (eq_refl (Some true)). Qed.
