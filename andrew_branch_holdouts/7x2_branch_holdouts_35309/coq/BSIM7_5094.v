(* BSIM7_5094.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5094) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11441503209 ops=71879061 p=12 *)
Lemma bsim_5094_00 : halts (TM_from_str "1RB0LA_0RC0LD_1RD0RD_1LE1RG_1LG0LF_0LB---_0RD1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 71879077). vm_cast_no_check (eq_refl (Some true)). Qed.
