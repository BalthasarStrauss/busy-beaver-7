(* BSIM7_6761.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6761) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10584928903 ops=197492720 p=11 *)
Lemma bsim_6761_00 : halts (TM_from_str "1RB0RF_1RC0RG_1RD0RF_1LE0LF_0RF0LE_1LG1RA_0LA---") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 197492736). vm_cast_no_check (eq_refl (Some true)). Qed.
