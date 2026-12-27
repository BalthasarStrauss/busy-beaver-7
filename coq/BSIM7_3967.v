(* BSIM7_3967.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3967) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=121957753728860 ops=29218110 p=12 *)
Lemma bsim_3967_00 : halts (TM_from_str "1RB0LF_1RC0RG_1RD1LF_1RE---_1RF0RA_1LA1LF_0RB0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29218126). vm_cast_no_check (eq_refl (Some true)). Qed.
