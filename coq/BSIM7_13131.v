(* BSIM7_13131.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13131) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=72585032504216 ops=22608270 p=12 *)
Lemma bsim_13131_00 : halts (TM_from_str "1RB1LB_1RC1RE_1RD0RA_1LB1LF_0RG0LF_1RE1LD_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22608286). vm_cast_no_check (eq_refl (Some true)). Qed.
