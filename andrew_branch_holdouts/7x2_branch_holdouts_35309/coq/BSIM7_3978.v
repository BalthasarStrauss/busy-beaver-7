(* BSIM7_3978.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3978) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=3651485682 ops=36837059 p=12 *)
Lemma bsim_3978_00 : ~ halts (TM_from_str "1RB1RE_1LC1RD_1LA0LC_1RA0RB_0RF0LD_1RA1RG_0LF---") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 36837075). vm_cast_no_check (eq_refl (Some false)). Qed.
