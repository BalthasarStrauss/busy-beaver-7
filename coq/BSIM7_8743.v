(* BSIM7_8743.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8743) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43512514327915 ops=40496479 p=8 *)
Lemma bsim_8743_00 : halts (TM_from_str "1RB1LF_0RC1RE_1RD0LA_1LB1RG_---1LA_0LA1RE_1RE0RD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 40496495). vm_cast_no_check (eq_refl (Some true)). Qed.
