(* BSIM7_16434.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16434) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=49140419816 ops=21846138 p=6 *)
Lemma bsim_16434_00 : halts (TM_from_str "1RB0RD_1RC---_0LA0LG_0RE1LG_1RF0LC_1LD1RA_1LE0RE") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 21846154). vm_cast_no_check (eq_refl (Some true)). Qed.
