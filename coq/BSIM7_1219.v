(* BSIM7_1219.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1219) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25249945183222 ops=20443700 p=12 *)
Lemma bsim_1219_00 : halts (TM_from_str "1RB1RE_0RC1RB_1RD1RF_1LE0LD_1RA1LD_1LG0RF_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20443716). vm_cast_no_check (eq_refl (Some true)). Qed.
