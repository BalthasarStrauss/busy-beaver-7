(* BSIM7_9768.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9768) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35266609980876 ops=42823030 p=12 *)
Lemma bsim_9768_00 : halts (TM_from_str "1RB1RE_1LC0LD_0RG1RD_1LE1LB_0RA1RF_0RC1RA_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42823046). vm_cast_no_check (eq_refl (Some true)). Qed.
