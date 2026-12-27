(* BSIM7_5220.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5220) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4468525709356 ops=23570710 p=12 *)
Lemma bsim_5220_00 : halts (TM_from_str "1RB1LD_1RC0RB_0LA0RB_1LD0RE_0LF0LE_1LG0RF_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23570726). vm_cast_no_check (eq_refl (Some true)). Qed.
