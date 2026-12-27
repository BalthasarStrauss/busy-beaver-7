(* BSIM7_6103.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6103) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10661763586117 ops=22600836 p=12 *)
Lemma bsim_6103_00 : halts (TM_from_str "1RB0RE_1LC1RF_1RB1LD_0LE0LA_1LB1LG_1RC0RB_0LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22600852). vm_cast_no_check (eq_refl (Some true)). Qed.
