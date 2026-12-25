(* BSIM7_1391.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1391) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50841876284 ops=23232289 p=12 *)
Lemma bsim_1391_00 : halts (TM_from_str "1RB1LD_1RC0RA_1LA0RF_0LE0LB_1LF0RD_0LA0RG_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23232305). vm_cast_no_check (eq_refl (Some true)). Qed.
