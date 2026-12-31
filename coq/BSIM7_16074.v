(* BSIM7_16074.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16074) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23653561796 ops=20006652 p=10 *)
Lemma bsim_16074_00 : halts (TM_from_str "1RB0LF_1RC0LA_1LD1RG_1RA0LE_0LD1LD_---0RA_0RD1RD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 20006668). vm_cast_no_check (eq_refl (Some true)). Qed.
