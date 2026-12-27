(* BSIM7_9141.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9141) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=48050238327356 ops=29898486 p=12 *)
Lemma bsim_9141_00 : halts (TM_from_str "1RB1LC_1RC0RB_1LD0LE_0LA1LD_1LF0RA_0LA1LG_0LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29898502). vm_cast_no_check (eq_refl (Some true)). Qed.
