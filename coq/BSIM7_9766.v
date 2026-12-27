(* BSIM7_9766.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9766) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=186782829511367 ops=42822866 p=12 *)
Lemma bsim_9766_00 : halts (TM_from_str "1RB1LG_1RC1LD_1LB0RG_1LE0LB_1RE1LF_---0LA_0RF0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42822882). vm_cast_no_check (eq_refl (Some true)). Qed.
