(* BSIM7_9015.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9015) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=134640263133274 ops=41367393 p=12 *)
Lemma bsim_9015_00 : halts (TM_from_str "1RB1LC_0LA0RD_1RD1LB_0RB0RE_0LF1LG_1RD1LF_0LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41367409). vm_cast_no_check (eq_refl (Some true)). Qed.
