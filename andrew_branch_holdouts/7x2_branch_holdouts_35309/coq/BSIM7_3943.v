(* BSIM7_3943.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3943) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=100861083504394 ops=36179579 p=12 *)
Lemma bsim_3943_00 : halts (TM_from_str "1RB1LE_0RC0RB_1LD1LA_0RA0LG_1RF0LC_1RE1LF_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36179595). vm_cast_no_check (eq_refl (Some true)). Qed.
