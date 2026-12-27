(* BSIM7_3962.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3962) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=48570393995890 ops=27750231 p=12 *)
Lemma bsim_3962_00 : ~ halts (TM_from_str "1RB0RF_1RC0RG_0LD0LC_1RE1LC_1RE1RF_0RA0RC_1LC---") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 27750247). vm_cast_no_check (eq_refl (Some false)). Qed.
