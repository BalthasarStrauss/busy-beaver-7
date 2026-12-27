(* BSIM7_9202.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9202) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=89173588231547 ops=38410338 p=12 *)
Lemma bsim_9202_00 : halts (TM_from_str "1RB0LD_1RC0RA_1LA0RF_1LA1RE_0LA---_0RG1RD_1LA0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38410354). vm_cast_no_check (eq_refl (Some true)). Qed.
