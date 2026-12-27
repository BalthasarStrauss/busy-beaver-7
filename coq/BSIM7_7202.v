(* BSIM7_7202.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7202) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=49692094738019 ops=35604056 p=12 *)
Lemma bsim_7202_00 : halts (TM_from_str "1RB0LF_1RC1RG_1RD0LF_1RE1RG_1RF---_1LC1LF_1RB0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35604072). vm_cast_no_check (eq_refl (Some true)). Qed.
