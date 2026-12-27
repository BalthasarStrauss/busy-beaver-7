(* BSIM7_11151.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11151) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=156163555078317 ops=42570279 p=12 *)
Lemma bsim_11151_00 : halts (TM_from_str "1RB---_0LC0RE_1LE1RD_1LB0RG_1LF1LD_1RD1LA_1RD0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42570295). vm_cast_no_check (eq_refl (Some true)). Qed.
