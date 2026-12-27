(* BSIM7_1939.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1939) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29466814400 ops=28045761 p=11 *)
Lemma bsim_1939_00 : halts (TM_from_str "1RB0RD_1RC0LG_1RD1LC_0LE1RA_1LF1LD_---1LB_1RE1LD") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 28045777). vm_cast_no_check (eq_refl (Some true)). Qed.
