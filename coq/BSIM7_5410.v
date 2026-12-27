(* BSIM7_5410.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5410) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17834267464178 ops=28299067 p=12 *)
Lemma bsim_5410_00 : halts (TM_from_str "1RB1RG_0LC1LG_1LE1RD_0RB---_1LF0LB_1RG0LD_0RG0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28299083). vm_cast_no_check (eq_refl (Some true)). Qed.
