(* BSIM7_9656.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9656) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=168805562957909 ops=29668093 p=12 *)
Lemma bsim_9656_00 : halts (TM_from_str "1RB0RG_1LC0RE_1LD0LC_1RB1RD_0RF1RB_1LG1RA_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29668109). vm_cast_no_check (eq_refl (Some true)). Qed.
