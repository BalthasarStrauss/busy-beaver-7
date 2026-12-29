(* BSIM7_15190.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15190) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=91642776149 ops=26271466 p=12 *)
Lemma bsim_15190_00 : halts (TM_from_str "1RB0RG_1LC0LE_---1LD_1LA0RF_1LB1RA_1RG1RD_1LE0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26271482). vm_cast_no_check (eq_refl (Some true)). Qed.
