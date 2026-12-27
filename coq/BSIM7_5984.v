(* BSIM7_5984.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5984) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36976595771349 ops=30712577 p=12 *)
Lemma bsim_5984_00 : halts (TM_from_str "1RB0RB_1RC0RE_1LD0RA_1LE1LD_1RF0LD_0RG1RB_1LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30712593). vm_cast_no_check (eq_refl (Some true)). Qed.
