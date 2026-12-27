(* BSIM7_5692.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5692) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=94271642538 ops=36085095 p=6 *)
Lemma bsim_5692_00 : halts (TM_from_str "1RB0LD_1LC1RE_0RA1LD_0LC0RA_1RA0RF_0RB0RG_1LF---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 36085111). vm_cast_no_check (eq_refl (Some true)). Qed.
