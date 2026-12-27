(* BSIM7_3188.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3188) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=86523210239 ops=22478865 p=12 *)
Lemma bsim_3188_00 : halts (TM_from_str "1RB1RD_1LC0RD_---1RD_1LF1RE_0RD1RB_0LG1LE_0LA0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22478881). vm_cast_no_check (eq_refl (Some true)). Qed.
