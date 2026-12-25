(* BSIM7_1147.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1147) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=24806107521248 ops=22244666 p=12 *)
Lemma bsim_1147_00 : halts (TM_from_str "1RB1LD_1RC1RB_1LD0RA_0LF0LE_---1LF_0LA1LG_0LC1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22244682). vm_cast_no_check (eq_refl (Some true)). Qed.
