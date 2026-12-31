(* BSIM7_16013.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16013) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28941422355294 ops=25389122 p=12 *)
Lemma bsim_16013_00 : halts (TM_from_str "1RB---_0RC1RE_1LC0LD_1RA1LF_0RB0RE_1LG1RG_0LA1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25389138). vm_cast_no_check (eq_refl (Some true)). Qed.
