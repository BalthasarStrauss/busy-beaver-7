(* BSIM7_2595.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2595) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=849349923 ops=18052491 p=11 *)
Lemma bsim_2595_00 : ~ halts (TM_from_str "1RB0LE_1LC0RE_0RA0LD_1LA0LA_0LC0LF_0RC1LG_0RF---") c0.
Proof. apply (accel_nonhalts _ 11 (N.to_nat 200000) 18052507). vm_cast_no_check (eq_refl (Some false)). Qed.
