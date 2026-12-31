(* BSIM7_16379.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16379) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18264626458 ops=21558890 p=7 *)
Lemma bsim_16379_00 : halts (TM_from_str "1RB---_1LC0RE_0LA1LD_1RB1LF_0RB1LA_1LD0LG_0LB1LG") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 21558906). vm_cast_no_check (eq_refl (Some true)). Qed.
