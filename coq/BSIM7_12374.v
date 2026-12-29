(* BSIM7_12374.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12374) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=335749552535 ops=35475609 p=8 *)
Lemma bsim_12374_00 : halts (TM_from_str "1RB1LF_0RC0RD_0RD0RB_1LE0LG_1LD0LF_0LA1LF_0LA---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 35475625). vm_cast_no_check (eq_refl (Some true)). Qed.
