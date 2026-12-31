(* BSIM7_18070.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18070) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=134731055671386 ops=20306528 p=12 *)
Lemma bsim_18070_00 : halts (TM_from_str "1RB1RF_1RC1RB_0RD1RE_0LE1RD_1LA0RA_---1LG_0RE0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20306544). vm_cast_no_check (eq_refl (Some true)). Qed.
