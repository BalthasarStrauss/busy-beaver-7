(* BSIM7_4133.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4133) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20217028770722 ops=35322135 p=12 *)
Lemma bsim_4133_00 : halts (TM_from_str "1RB1RF_1LC0LA_---1LD_1LE1LD_1LF1LG_1RA0RA_0LC0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35322151). vm_cast_no_check (eq_refl (Some true)). Qed.
