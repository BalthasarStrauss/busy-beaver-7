(* BSIM7_6784.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6784) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=53604577970835 ops=20532388 p=9 *)
Lemma bsim_6784_00 : halts (TM_from_str "1RB0RB_1RC0LE_1LD0RA_1LB1LC_1LD0LF_1LG---_0LA1LC") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 20532404). vm_cast_no_check (eq_refl (Some true)). Qed.
