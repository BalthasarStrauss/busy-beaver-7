(* BSIM7_5883.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5883) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63851666263105 ops=36862023 p=12 *)
Lemma bsim_5883_00 : halts (TM_from_str "1RB1RF_0RC0LC_1LD1RA_1LE0LD_0LG0LF_0RA1RG_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36862039). vm_cast_no_check (eq_refl (Some true)). Qed.
