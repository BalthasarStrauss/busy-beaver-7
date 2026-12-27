(* BSIM7_5900.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5900) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=866245356784 ops=36963056 p=10 *)
Lemma bsim_5900_00 : halts (TM_from_str "1RB0RC_0LC0LD_1RF1LA_1LB0LE_1RD0RG_0RE1LC_1RA---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 36963072). vm_cast_no_check (eq_refl (Some true)). Qed.
