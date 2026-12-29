(* BSIM7_14323.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14323) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=64745839937 ops=21075994 p=12 *)
Lemma bsim_14323_00 : halts (TM_from_str "1RB1LG_0LC1LE_---0RD_1LA1RD_1LC0LF_1RF0RD_1LA0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21076010). vm_cast_no_check (eq_refl (Some true)). Qed.
