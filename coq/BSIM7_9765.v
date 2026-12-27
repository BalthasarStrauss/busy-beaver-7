(* BSIM7_9765.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9765) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=186782829511367 ops=42822866 p=12 *)
Lemma bsim_9765_00 : halts (TM_from_str "1RB1LF_1RC1LD_1LB0RF_1LE0LB_1LF1LG_0RG0RA_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42822882). vm_cast_no_check (eq_refl (Some true)). Qed.
