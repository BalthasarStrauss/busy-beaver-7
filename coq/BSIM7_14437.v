(* BSIM7_14437.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14437) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=59336485975 ops=22333903 p=8 *)
Lemma bsim_14437_00 : halts (TM_from_str "1RB0LB_0LC0RE_1LD1RD_1LE1LF_0RB1LA_0LG1LB_0LB---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 22333919). vm_cast_no_check (eq_refl (Some true)). Qed.
