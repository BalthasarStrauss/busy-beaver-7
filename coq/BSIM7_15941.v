(* BSIM7_15941.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15941) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1425839596548 ops=27786392 p=4 *)
Lemma bsim_15941_00 : halts (TM_from_str "1RB0RA_1RC0RA_0LD0RF_1LE1RD_0LA0LC_1RG---_1RD0RB") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 27786408). vm_cast_no_check (eq_refl (Some true)). Qed.
