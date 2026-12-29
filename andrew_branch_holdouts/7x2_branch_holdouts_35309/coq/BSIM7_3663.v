(* BSIM7_3663.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3663) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37370913103 ops=32413101 p=12 *)
Lemma bsim_3663_00 : halts (TM_from_str "1RB---_1LC1LF_1RD1LC_1RD0RE_1LB1RE_1LG0LC_0RA0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32413117). vm_cast_no_check (eq_refl (Some true)). Qed.
