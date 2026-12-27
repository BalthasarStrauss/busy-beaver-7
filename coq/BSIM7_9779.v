(* BSIM7_9779.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9779) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=223476097913 ops=42847687 p=12 *)
Lemma bsim_9779_00 : halts (TM_from_str "1RB1RA_1LC1RG_0RA1LD_0LE0LF_0RF0LF_1LB1RE_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42847703). vm_cast_no_check (eq_refl (Some true)). Qed.
