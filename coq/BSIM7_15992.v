(* BSIM7_15992.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15992) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36401752014488 ops=23536264 p=10 *)
Lemma bsim_15992_00 : halts (TM_from_str "1RB1LD_1RC0RB_1LA1LF_0LG0LE_0RF---_1LG1RB_0LC1LA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 23536280). vm_cast_no_check (eq_refl (Some true)). Qed.
