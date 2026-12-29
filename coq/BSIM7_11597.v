(* BSIM7_11597.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11597) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20217039697426 ops=35923804 p=12 *)
Lemma bsim_11597_00 : halts (TM_from_str "1RB1RG_1RC0LA_0LD0RA_---1LE_1LF1LE_0LA1LC_1RA0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35923820). vm_cast_no_check (eq_refl (Some true)). Qed.
