(* BSIM7_4121.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4121) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29133444709 ops=34037591 p=12 *)
Lemma bsim_4121_00 : halts (TM_from_str "1RB0LF_0RC1LB_1LD0RF_1LE0LC_0LA1LC_0LG0RA_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34037607). vm_cast_no_check (eq_refl (Some true)). Qed.
