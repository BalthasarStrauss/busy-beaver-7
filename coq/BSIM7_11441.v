(* BSIM7_11441.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11441) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=181954483690 ops=47398731 p=8 *)
Lemma bsim_11441_00 : halts (TM_from_str "1RB1LD_1LC---_1RF1RD_1RC0LE_0RC1LF_1RG0LA_0RB0RE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 47398747). vm_cast_no_check (eq_refl (Some true)). Qed.
