(* BSIM7_17904.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17904) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=293677004772 ops=21169716 p=8 *)
Lemma bsim_17904_00 : halts (TM_from_str "1RB0LE_1LC1RE_---1LD_0RA0LF_1RA0RD_1LG0LA_1LD1LC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 21169732). vm_cast_no_check (eq_refl (Some true)). Qed.
