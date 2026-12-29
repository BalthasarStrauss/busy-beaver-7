(* BSIM7_2135.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2135) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7981694335597 ops=8970773 p=12 *)
Lemma bsim_2135_00 : halts (TM_from_str "1RB0RA_1LC1RG_1RA0LD_0LE1RE_1LF0RA_0LC1LE_0RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 8970789). vm_cast_no_check (eq_refl (Some true)). Qed.
