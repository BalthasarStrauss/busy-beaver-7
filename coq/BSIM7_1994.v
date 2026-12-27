(* BSIM7_1994.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1994) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12472740875949 ops=28742941 p=12 *)
Lemma bsim_1994_00 : halts (TM_from_str "1RB1LF_0RC0RD_1LA1RB_1RE0RG_1LF1RC_0LA0LF_1RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28742957). vm_cast_no_check (eq_refl (Some true)). Qed.
