(* BSIM7_16724.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16724) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=349969262702515 ops=20869426 p=10 *)
Lemma bsim_16724_00 : halts (TM_from_str "1RB0RC_0RC1RG_1RD0LE_1LE1LF_1RA0LD_0RB0LF_0LC---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 20869442). vm_cast_no_check (eq_refl (Some true)). Qed.
