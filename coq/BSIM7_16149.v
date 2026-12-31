(* BSIM7_16149.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16149) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18110537450099 ops=20482885 p=12 *)
Lemma bsim_16149_00 : halts (TM_from_str "1RB0LF_1LC0RF_1LA0LD_1LE0LG_0LB0LA_1RB0RF_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20482901). vm_cast_no_check (eq_refl (Some true)). Qed.
