(* BSIM7_12847.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12847) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3277761350440 ops=29865552 p=8 *)
Lemma bsim_12847_00 : halts (TM_from_str "1RB0LF_1RC0RB_1LD0RE_0LA0LC_1RB1RD_1LG---_0LC1RD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 29865568). vm_cast_no_check (eq_refl (Some true)). Qed.
