(* BSIM7_2826.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2826) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=149340106995373 ops=35386522 p=12 *)
Lemma bsim_2826_00 : halts (TM_from_str "1RB0LD_0RC1RE_1RD---_1LA1LD_0RF1RG_1LD0RA_1RF0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35386538). vm_cast_no_check (eq_refl (Some true)). Qed.
