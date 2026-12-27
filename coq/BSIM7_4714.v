(* BSIM7_4714.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4714) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=60654243562258 ops=32422544 p=12 *)
Lemma bsim_4714_00 : halts (TM_from_str "1RB1LB_1RC1RF_1RD0RA_1LE0LC_0RA1LD_0RG0LE_---1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32422560). vm_cast_no_check (eq_refl (Some true)). Qed.
