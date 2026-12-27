(* BSIM7_3358.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3358) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=126836282278 ops=38481762 p=12 *)
Lemma bsim_3358_00 : ~ halts (TM_from_str "1RB1RE_0LC0LF_---1LD_1LE0LA_0RA1LB_0LG0LG_1RG1RA") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 38481778). vm_cast_no_check (eq_refl (Some false)). Qed.
