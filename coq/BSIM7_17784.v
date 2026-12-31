(* BSIM7_17784.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17784) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=10315258067 ops=864067 p=8 *)
Lemma bsim_17784_00 : ~ halts (TM_from_str "1RB0LF_0LC1RD_---1LA_1RE1LB_1RF1RE_1LG0RE_1LD0LA") c0.
Proof. apply (accel_nonhalts _ 8 (N.to_nat 200000) 864083). vm_cast_no_check (eq_refl (Some false)). Qed.
