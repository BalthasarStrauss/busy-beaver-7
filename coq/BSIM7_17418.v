(* BSIM7_17418.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17418) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39392048284 ops=23987805 p=12 *)
Lemma bsim_17418_00 : halts (TM_from_str "1RB1LG_1RC0RA_0LD0RG_---1LE_0LA1LF_1LE0LB_0RD1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23987821). vm_cast_no_check (eq_refl (Some true)). Qed.
