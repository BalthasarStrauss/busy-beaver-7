(* BSIM7_16498.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16498) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=40581306607194 ops=22038838 p=12 *)
Lemma bsim_16498_00 : halts (TM_from_str "1RB---_1LC1LF_1LF0LD_1LE1LA_0LB0RG_1RE1LE_0RD1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22038854). vm_cast_no_check (eq_refl (Some true)). Qed.
