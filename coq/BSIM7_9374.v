(* BSIM7_9374.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9374) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=107939460999113 ops=42115184 p=10 *)
Lemma bsim_9374_00 : halts (TM_from_str "1RB1RG_0LB0RC_1RD0LF_1RE0LA_1LF1RA_1LC0LF_0RD---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 42115200). vm_cast_no_check (eq_refl (Some true)). Qed.
