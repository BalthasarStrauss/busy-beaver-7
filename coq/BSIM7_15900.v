(* BSIM7_15900.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15900) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=101375870462887 ops=27609694 p=12 *)
Lemma bsim_15900_00 : halts (TM_from_str "1RB0LA_0RC0RG_1LC1RD_0RE1LA_1RA0RF_0LC0LD_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27609710). vm_cast_no_check (eq_refl (Some true)). Qed.
