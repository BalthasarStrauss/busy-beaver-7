(* BSIM7_17378.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17378) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=40144123443170 ops=24385655 p=12 *)
Lemma bsim_17378_00 : halts (TM_from_str "1RB0LF_1RC0RE_1LD1RE_1LE0LD_0RA1RF_1RE1RG_1LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24385671). vm_cast_no_check (eq_refl (Some true)). Qed.
