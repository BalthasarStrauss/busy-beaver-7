(* BSIM7_9328.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9328) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=6282680005037 ops=41796503 p=6 *)
Lemma bsim_9328_00 : halts (TM_from_str "1RB0RA_1RC0LD_0LD0RG_---1LE_1RA0LF_1LE0LA_1LF0RD") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 41796519). vm_cast_no_check (eq_refl (Some true)). Qed.
