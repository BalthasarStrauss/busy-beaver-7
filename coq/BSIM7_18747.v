(* BSIM7_18747.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18747) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=109951362009851 ops=24726132 p=10 *)
Lemma bsim_18747_00 : halts (TM_from_str "1RB---_1LC0RG_1LA0LD_1LE1RG_1LF0LC_0LG1LA_1LB0RD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 24726148). vm_cast_no_check (eq_refl (Some true)). Qed.
