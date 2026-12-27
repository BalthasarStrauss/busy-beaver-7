(* BSIM7_9726.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9726) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=216598510685614 ops=42439316 p=10 *)
Lemma bsim_9726_00 : halts (TM_from_str "1RB0LA_1LC0RD_0LD1LA_1RG1LE_1LF---_1LC0LB_1RF0RG") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 42439332). vm_cast_no_check (eq_refl (Some true)). Qed.
