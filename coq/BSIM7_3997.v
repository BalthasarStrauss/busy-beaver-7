(* BSIM7_3997.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3997) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22402634090268 ops=33303826 p=12 *)
Lemma bsim_3997_00 : halts (TM_from_str "1RB---_1LC1RF_1LD0LD_1RE1LG_0RB0LB_0RE0RA_1RD0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33303842). vm_cast_no_check (eq_refl (Some true)). Qed.
