(* BSIM7_2216.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2216) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=943166762 ops=11109350 p=12 *)
Lemma bsim_2216_00 : ~ halts (TM_from_str "1RB1LA_0RC1RD_0RD0RF_1LE0RB_0LE1LA_0RE1RG_0LF---") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 11109366). vm_cast_no_check (eq_refl (Some false)). Qed.
