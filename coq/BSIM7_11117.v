(* BSIM7_11117.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11117) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=89958695331 ops=35872019 p=12 *)
Lemma bsim_11117_00 : halts (TM_from_str "1RB1LE_1RC1RA_0LD0RA_1RE1LD_0RG0RF_1LA0LF_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35872035). vm_cast_no_check (eq_refl (Some true)). Qed.
