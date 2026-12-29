(* BSIM7_14875.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14875) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54155382430 ops=23768226 p=12 *)
Lemma bsim_14875_00 : halts (TM_from_str "1RB1LA_0RC1RD_1LC0LA_1RG1RE_0LA0RF_0RA0RC_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23768242). vm_cast_no_check (eq_refl (Some true)). Qed.
