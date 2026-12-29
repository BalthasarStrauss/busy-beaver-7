(* BSIM7_6424.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6424) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=21517479596 ops=122567759 p=12 *)
Lemma bsim_6424_00 : halts (TM_from_str "1RB---_1LC0LD_0LD0LC_1RE1LG_0RF0LC_1RD1RA_1RF0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 122567775). vm_cast_no_check (eq_refl (Some true)). Qed.
