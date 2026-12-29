(* BSIM7_6301.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6301) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=71579041559 ops=115219027 p=4 *)
Lemma bsim_6301_00 : halts (TM_from_str "1RB1LF_0RC0RB_1RD0RA_1LE---_1RC1LE_0LA0LG_1LD0RG") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 115219043). vm_cast_no_check (eq_refl (Some true)). Qed.
