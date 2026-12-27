(* BSIM7_3319.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3319) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=88547789409258 ops=36061738 p=12 *)
Lemma bsim_3319_00 : halts (TM_from_str "1RB1LB_1LC0RG_1RG1RD_0LB1LE_---1LF_1LD0LA_0RE1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36061754). vm_cast_no_check (eq_refl (Some true)). Qed.
