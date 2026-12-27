(* BSIM7_4239.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4239) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37623005393272 ops=30979932 p=12 *)
Lemma bsim_4239_00 : halts (TM_from_str "1RB0LD_0LC0RF_0RD1LB_1LE0LB_1LA1LE_---1RG_0RB0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30979948). vm_cast_no_check (eq_refl (Some true)). Qed.
