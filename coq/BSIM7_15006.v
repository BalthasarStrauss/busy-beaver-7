(* BSIM7_15006.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15006) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54175899498 ops=26165233 p=12 *)
Lemma bsim_15006_00 : halts (TM_from_str "1RB0RD_0RC1RA_1LD0RG_1RE1LF_---0LD_0LG1LD_1RB1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26165249). vm_cast_no_check (eq_refl (Some true)). Qed.
