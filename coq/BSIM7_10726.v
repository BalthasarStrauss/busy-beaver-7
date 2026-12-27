(* BSIM7_10726.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10726) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=129547825053303 ops=44916821 p=12 *)
Lemma bsim_10726_00 : halts (TM_from_str "1RB0LB_0LC1LD_1RA1LC_1RE1LF_0RB0RE_1LC0LG_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44916837). vm_cast_no_check (eq_refl (Some true)). Qed.
