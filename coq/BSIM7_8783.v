(* BSIM7_8783.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8783) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=175921718019989 ops=40502298 p=12 *)
Lemma bsim_8783_00 : halts (TM_from_str "1RB1LC_0RC0RB_0LD0RF_1LE0RG_0LA1LD_1LA0LG_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40502314). vm_cast_no_check (eq_refl (Some true)). Qed.
