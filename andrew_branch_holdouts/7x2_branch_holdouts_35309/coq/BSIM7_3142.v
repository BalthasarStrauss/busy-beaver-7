(* BSIM7_3142.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3142) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36188310218 ops=26172761 p=12 *)
Lemma bsim_3142_00 : halts (TM_from_str "1RB1LB_1LC0RD_1LF1RD_1RC0LE_1RG1LD_1LE0LA_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26172777). vm_cast_no_check (eq_refl (Some true)). Qed.
