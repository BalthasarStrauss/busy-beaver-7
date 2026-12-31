(* BSIM7_15936.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15936) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22422138951857 ops=27770891 p=12 *)
Lemma bsim_15936_00 : halts (TM_from_str "1RB0LD_1RC0RF_0LA---_1RA1LE_1LF1LG_1RB1RD_0LE0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27770907). vm_cast_no_check (eq_refl (Some true)). Qed.
