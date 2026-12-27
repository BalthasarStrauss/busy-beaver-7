(* BSIM7_3609.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3609) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7071255699818 ops=39531277 p=8 *)
Lemma bsim_3609_00 : halts (TM_from_str "1RB1LE_1RC0RD_0LD0RB_0LA1LD_1LG0LF_1LD1LC_---0LF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 39531293). vm_cast_no_check (eq_refl (Some true)). Qed.
