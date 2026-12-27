(* BSIM7_3305.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3305) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=112698839603 ops=37944891 p=12 *)
Lemma bsim_3305_00 : halts (TM_from_str "1RB1RF_0LC1LG_---1LD_1LE0LA_1RA1LB_0RA0RD_1LD1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37944907). vm_cast_no_check (eq_refl (Some true)). Qed.
