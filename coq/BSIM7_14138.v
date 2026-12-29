(* BSIM7_14138.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14138) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26217083644894 ops=20749301 p=12 *)
Lemma bsim_14138_00 : halts (TM_from_str "1RB1LF_1LC1RF_1LB1LD_0LE0LC_1RA1LA_0RG0RD_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20749317). vm_cast_no_check (eq_refl (Some true)). Qed.
