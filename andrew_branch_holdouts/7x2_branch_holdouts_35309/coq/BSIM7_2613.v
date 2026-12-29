(* BSIM7_2613.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2613) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28000381336 ops=18289827 p=12 *)
Lemma bsim_2613_00 : halts (TM_from_str "1RB---_1RC0RF_1LD1RD_1RG1LE_0LF0LB_1RB1LE_0LA1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 18289843). vm_cast_no_check (eq_refl (Some true)). Qed.
