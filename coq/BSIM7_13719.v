(* BSIM7_13719.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13719) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34461517617324 ops=20547193 p=10 *)
Lemma bsim_13719_00 : halts (TM_from_str "1RB1LB_0LC0RE_1LE1RD_1RC0RD_---1LF_0LG1LG_0LA0LD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 20547209). vm_cast_no_check (eq_refl (Some true)). Qed.
