(* BSIM7_13637.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13637) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3313724523826 ops=20169562 p=12 *)
Lemma bsim_13637_00 : halts (TM_from_str "1RB1RF_1LC1LD_0RB0LB_1LE0RA_1RF1LF_1LG1RD_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20169578). vm_cast_no_check (eq_refl (Some true)). Qed.
