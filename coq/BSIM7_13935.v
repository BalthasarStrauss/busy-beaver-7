(* BSIM7_13935.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13935) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23304061615427 ops=23058731 p=8 *)
Lemma bsim_13935_00 : halts (TM_from_str "1RB1LF_1RC---_1RD1LE_1LE0RG_1RE1LA_1LC0LA_0RD1RG") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 23058747). vm_cast_no_check (eq_refl (Some true)). Qed.
