(* BSIM7_18310.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18310) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61422890395419 ops=22623978 p=12 *)
Lemma bsim_18310_00 : halts (TM_from_str "1RB1RE_0RC0RA_1LD0RD_1RE---_1RG1LF_1LA0LF_0RF0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22623994). vm_cast_no_check (eq_refl (Some true)). Qed.
