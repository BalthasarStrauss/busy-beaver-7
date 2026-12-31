(* BSIM7_17626.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17626) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=337689635521761 ops=20869426 p=10 *)
Lemma bsim_17626_00 : halts (TM_from_str "1RB0RF_0RC1RG_1RD0LE_1LE1LF_1RA0LD_0RB0LF_0LC---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 20869442). vm_cast_no_check (eq_refl (Some true)). Qed.
