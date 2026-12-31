(* BSIM7_18447.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18447) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19013431004745 ops=23270325 p=12 *)
Lemma bsim_18447_00 : halts (TM_from_str "1RB---_0RC1RB_1LD0LF_1LE0RB_0LA1LF_0RG1LF_1LC0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23270341). vm_cast_no_check (eq_refl (Some true)). Qed.
