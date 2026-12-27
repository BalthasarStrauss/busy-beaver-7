(* BSIM7_7799.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7799) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35230188477 ops=30827423 p=12 *)
Lemma bsim_7799_00 : halts (TM_from_str "1RB0LA_1RC0LC_0RD0RA_1LE0LD_0LF1LB_1LA1LG_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30827439). vm_cast_no_check (eq_refl (Some true)). Qed.
