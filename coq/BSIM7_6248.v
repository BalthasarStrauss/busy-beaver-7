(* BSIM7_6248.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6248) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=703687726991454 ops=38027306 p=12 *)
Lemma bsim_6248_00 : halts (TM_from_str "1RB0LC_1RC1RE_1RD0LD_0RE0LC_1LF1RG_1LA---_0RA0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38027322). vm_cast_no_check (eq_refl (Some true)). Qed.
