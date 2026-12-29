(* BSIM7_12769.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12769) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=84387734349069 ops=20461269 p=8 *)
Lemma bsim_12769_00 : halts (TM_from_str "1RB1LB_0RC0LD_1RD0LA_1LE0RB_0LF1LD_1LG0RE_0LA---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 20461285). vm_cast_no_check (eq_refl (Some true)). Qed.
