(* BSIM7_5669.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5669) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=128669927204535 ops=35888781 p=12 *)
Lemma bsim_5669_00 : halts (TM_from_str "1RB0LD_1RC0RB_1LD0RA_0LF1LE_0LG0LA_---1LE_0LA0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35888797). vm_cast_no_check (eq_refl (Some true)). Qed.
