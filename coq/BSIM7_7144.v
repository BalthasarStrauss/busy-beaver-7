(* BSIM7_7144.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7144) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=57733223462660 ops=27272325 p=12 *)
Lemma bsim_7144_00 : halts (TM_from_str "1RB1LF_1LC1LA_---1LD_1RE0RD_1LA1RD_0LG1RG_0LA1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27272341). vm_cast_no_check (eq_refl (Some true)). Qed.
