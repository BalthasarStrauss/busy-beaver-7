(* BSIM7_12639.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12639) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=257585317680389 ops=23358453 p=12 *)
Lemma bsim_12639_00 : halts (TM_from_str "1RB---_1RC0LC_1LD0RG_1LE0LE_0RF0LE_0LC1LB_0RE1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23358469). vm_cast_no_check (eq_refl (Some true)). Qed.
