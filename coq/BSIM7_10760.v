(* BSIM7_10760.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10760) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28530564909390 ops=45109941 p=12 *)
Lemma bsim_10760_00 : halts (TM_from_str "1RB1LA_1LC0RC_1LF0RD_1RG1LE_0LC---_1LD0LA_0RA0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45109957). vm_cast_no_check (eq_refl (Some true)). Qed.
