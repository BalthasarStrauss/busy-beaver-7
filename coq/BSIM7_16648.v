(* BSIM7_16648.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16648) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61422890143385 ops=22623978 p=12 *)
Lemma bsim_16648_00 : halts (TM_from_str "1RB1RE_0RC0RA_1LD0RD_1RE---_1LG1LF_1LA0LF_0RF1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22623994). vm_cast_no_check (eq_refl (Some true)). Qed.
