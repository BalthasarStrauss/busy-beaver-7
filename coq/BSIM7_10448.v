(* BSIM7_10448.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10448) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=144731001567665 ops=44563267 p=10 *)
Lemma bsim_10448_00 : halts (TM_from_str "1RB---_1LC0RC_1LA1RD_1RG1LE_0RB0LF_0LE1LD_1RA1LB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 44563283). vm_cast_no_check (eq_refl (Some true)). Qed.
