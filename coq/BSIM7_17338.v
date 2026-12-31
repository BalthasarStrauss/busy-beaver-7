(* BSIM7_17338.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17338) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28453742664 ops=23029608 p=12 *)
Lemma bsim_17338_00 : halts (TM_from_str "1RB0LE_1LC1RA_---1RD_0RE1LD_1RF1LA_1RG1RC_1LD0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23029624). vm_cast_no_check (eq_refl (Some true)). Qed.
