(* BSIM7_12831.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12831) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=142118029633154 ops=27667649 p=12 *)
Lemma bsim_12831_00 : halts (TM_from_str "1RB1RC_0LA0RB_1RD0LC_0RE0RF_1LF---_0LG0RD_1RA1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27667665). vm_cast_no_check (eq_refl (Some true)). Qed.
