(* BSIM7_12422.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12422) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2915175603445 ops=20237931 p=12 *)
Lemma bsim_12422_00 : halts (TM_from_str "1RB1RD_1RC0RA_0RD1RB_1LE0RG_0LF0LE_0RB1LE_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20237947). vm_cast_no_check (eq_refl (Some true)). Qed.
