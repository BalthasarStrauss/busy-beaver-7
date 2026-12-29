(* BSIM7_13070.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13070) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=111345716571645 ops=34399110 p=12 *)
Lemma bsim_13070_00 : halts (TM_from_str "1RB1LD_1RC0RB_1LA0LG_0LF0LE_0RE1LC_1LA1RC_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34399126). vm_cast_no_check (eq_refl (Some true)). Qed.
