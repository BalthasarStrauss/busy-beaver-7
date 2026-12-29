(* BSIM7_5091.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5091) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11441503169 ops=71879060 p=12 *)
Lemma bsim_5091_00 : halts (TM_from_str "1RB0LA_0RC0LD_1RD1LD_1LE1RG_1LG0LF_0LB---_0RD1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 71879076). vm_cast_no_check (eq_refl (Some true)). Qed.
