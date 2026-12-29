(* BSIM7_11714.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11714) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30407673172 ops=23046024 p=12 *)
Lemma bsim_11714_00 : halts (TM_from_str "1RB---_1RC0LC_0RD0RE_1LE0RF_0LB0LE_1RD0RG_1LG0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23046040). vm_cast_no_check (eq_refl (Some true)). Qed.
