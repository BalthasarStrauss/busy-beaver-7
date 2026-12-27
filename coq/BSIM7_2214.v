(* BSIM7_2214.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2214) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=47493952977 ops=31195476 p=6 *)
Lemma bsim_2214_00 : halts (TM_from_str "1RB0LG_1LC0LF_---1RD_1LE0RD_1RC1LB_0LA1LD_1LA1LG") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 31195492). vm_cast_no_check (eq_refl (Some true)). Qed.
