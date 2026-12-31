(* BSIM7_18631.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18631) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=69110546266 ops=24006041 p=12 *)
Lemma bsim_18631_00 : halts (TM_from_str "1RB0LD_1RC0RF_0LD---_1RE1LD_1RF1LA_0RA0LG_0RE1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24006057). vm_cast_no_check (eq_refl (Some true)). Qed.
