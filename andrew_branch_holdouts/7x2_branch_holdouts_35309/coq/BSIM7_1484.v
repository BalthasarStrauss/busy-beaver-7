(* BSIM7_1484.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1484) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=4625273073 ops=2737441 p=7 *)
Lemma bsim_1484_00 : ~ halts (TM_from_str "1RB0LA_0RC0RD_1LC1LA_0RG1RE_0RB1RF_1RA1RE_0LD---") c0.
Proof. apply (accel_nonhalts _ 7 (N.to_nat 200000) 2737457). vm_cast_no_check (eq_refl (Some false)). Qed.
