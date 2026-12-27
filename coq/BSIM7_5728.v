(* BSIM7_5728.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5728) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38356040291011 ops=21502672 p=8 *)
Lemma bsim_5728_00 : halts (TM_from_str "1RB0RA_1LC0RA_1RE1LD_0LE1LG_1LF1RE_0LB0LA_1RB---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 21502688). vm_cast_no_check (eq_refl (Some true)). Qed.
