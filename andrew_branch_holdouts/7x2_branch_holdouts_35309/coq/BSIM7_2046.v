(* BSIM7_2046.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2046) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22906493446 ops=8257555 p=12 *)
Lemma bsim_2046_00 : halts (TM_from_str "1RB1LD_1RC0RG_1LA1LC_1LA0LE_1LF1RG_0LA---_0LC0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 8257571). vm_cast_no_check (eq_refl (Some true)). Qed.
