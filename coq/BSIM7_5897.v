(* BSIM7_5897.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5897) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=75882215078 ops=36922459 p=12 *)
Lemma bsim_5897_00 : halts (TM_from_str "1RB0LD_1RC1RA_1LA1RE_1LA1LC_---1RF_0RG1LA_0RA1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36922475). vm_cast_no_check (eq_refl (Some true)). Qed.
