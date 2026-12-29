(* BSIM7_2537.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2537) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11349392424178 ops=17232473 p=12 *)
Lemma bsim_2537_00 : halts (TM_from_str "1RB1LF_0LC---_1LE1RD_0RC0RD_1LF0LB_1LG0LB_0LA1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 17232489). vm_cast_no_check (eq_refl (Some true)). Qed.
