(* BSIM7_17724.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17724) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13843286927433 ops=22574121 p=9 *)
Lemma bsim_17724_00 : halts (TM_from_str "1RB---_1RC0RB_1LD0RE_0LF1LC_1RB1LD_1LG0LA_1LE0LF") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 22574137). vm_cast_no_check (eq_refl (Some true)). Qed.
