(* BSIM7_10994.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10994) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4965049572114 ops=46514925 p=8 *)
Lemma bsim_10994_00 : halts (TM_from_str "1RB---_0LC0LB_1RG0RD_1LE0LD_1RF0LG_0RG0RE_1LD0RA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 46514941). vm_cast_no_check (eq_refl (Some true)). Qed.
