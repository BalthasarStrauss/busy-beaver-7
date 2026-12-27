(* BSIM7_7997.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7997) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13488355618682 ops=22046551 p=9 *)
Lemma bsim_7997_00 : halts (TM_from_str "1RB1LE_0RC0LD_1RD0RF_1LA0RA_0LB---_0LG1RG_0LA0RB") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 22046567). vm_cast_no_check (eq_refl (Some true)). Qed.
