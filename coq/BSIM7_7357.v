(* BSIM7_7357.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7357) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=60544524544757 ops=20716541 p=12 *)
Lemma bsim_7357_00 : halts (TM_from_str "1RB0LB_1LC0RG_0LA0RD_1LA1LE_0LF---_0LD0LC_0RA0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20716557). vm_cast_no_check (eq_refl (Some true)). Qed.
