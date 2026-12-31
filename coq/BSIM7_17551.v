(* BSIM7_17551.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17551) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42320472308541 ops=22566250 p=10 *)
Lemma bsim_17551_00 : halts (TM_from_str "1RB0LG_0RC0LE_0RD0RB_1LD1LB_1LF---_0LA0RA_0LF0LA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 22566266). vm_cast_no_check (eq_refl (Some true)). Qed.
