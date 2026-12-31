(* BSIM7_16352.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16352) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27172825005970 ops=21498669 p=10 *)
Lemma bsim_16352_00 : halts (TM_from_str "1RB---_1LC1RF_1LD0LD_0LE1LC_1RF1LG_0RB0RF_1LB0LA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 21498685). vm_cast_no_check (eq_refl (Some true)). Qed.
