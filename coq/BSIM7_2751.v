(* BSIM7_2751.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2751) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=139587438180 ops=30438178 p=10 *)
Lemma bsim_2751_00 : halts (TM_from_str "1RB0LD_0RC0RB_0LD0RE_1LE0LF_0LF0RB_1LA0LG_1LF---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 30438194). vm_cast_no_check (eq_refl (Some true)). Qed.
