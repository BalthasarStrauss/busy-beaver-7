(* BSIM7_1734.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1734) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=2747519892 ops=4621900 p=6 *)
Lemma bsim_1734_00 : ~ halts (TM_from_str "1RB1LA_1RC0RF_0RD1RG_1LE1RE_0LA0LE_0RE1LC_0LC---") c0.
Proof. apply (accel_nonhalts _ 6 (N.to_nat 200000) 4621916). vm_cast_no_check (eq_refl (Some false)). Qed.
