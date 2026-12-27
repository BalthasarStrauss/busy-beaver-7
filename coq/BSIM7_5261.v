(* BSIM7_5261.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5261) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34546438253404 ops=29273321 p=12 *)
Lemma bsim_5261_00 : halts (TM_from_str "1RB0LF_1LC0RE_0LC0LD_1LA1LC_1RA1RG_---0RE_1LF0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29273337). vm_cast_no_check (eq_refl (Some true)). Qed.
