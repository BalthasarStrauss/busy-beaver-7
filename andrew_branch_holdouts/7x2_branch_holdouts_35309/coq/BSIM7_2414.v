(* BSIM7_2414.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2414) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=1101017072 ops=16261684 p=12 *)
Lemma bsim_2414_00 : ~ halts (TM_from_str "1RB1LA_0RC1RE_1LD0RB_1RA0LD_1RF1RC_1LA1RG_0LF---") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 16261700). vm_cast_no_check (eq_refl (Some false)). Qed.
