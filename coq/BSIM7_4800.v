(* BSIM7_4800.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4800) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=135333595803176 ops=26591192 p=12 *)
Lemma bsim_4800_00 : halts (TM_from_str "1RB0LG_1LC0RB_1LE0RD_1RE1LA_0RC0LF_0LD0LA_1LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26591208). vm_cast_no_check (eq_refl (Some true)). Qed.
